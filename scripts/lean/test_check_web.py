"""Run after leanblueprint web. Mutate temporary HTML copies only."""
import shutil
import tempfile
import unittest
from pathlib import Path

from check_web import architect, check, f


class WebChecks(unittest.TestCase):
    def test_rendered_chapter(self):
        source = f.ROOT / "blueprint/web"
        nodes = architect.tags(f.closure(f.group("foundations").impl))
        docs = sorted((f.ROOT / "docs/成果").glob("01_*/*/01.*.md"))
        self.assertEqual(check(source, nodes, docs), [])
        with tempfile.TemporaryDirectory() as directory:
            web = Path(directory)
            for page in source.glob("*.html"):
                shutil.copyfile(page, web / page.name)
            path = next(p for p in web.glob("sect*.html")
                        if 'id="observer.extension"' in p.read_text(encoding="utf8"))
            text = path.read_text(encoding="utf8")
            for original, changed, message in [
                ('id="observer.extension"', 'id="observer.free"', "出现 0 次"),
                ('id="observer.extension"', 'id="observer.free"', "出现 2 次"),
                ("指定空间的同一见证", "不同的见证", "标题不符"),
                ("存在同一实自由块", "不存在实自由块", "陈述正文不符"),
                ("在实域补齐缺少的基方向", "删除证明步骤", "证明缺失或内容不符"),
                ("1.1.1 系统模型与可行设计", "1.1.2 系统模型与可行设计", "所属小节"),
                ("#doc/" + nodes["observer.extension"][0], "#doc/Other", "声明或链接不符"),
            ]:
                with self.subTest(original=original, expected=message):
                    self.assertIn(original, text)
                    path.write_text(text.replace(original, changed), encoding="utf8")
                    errors = check(web, nodes, docs)
                    self.assertTrue(any(message in e for e in errors), errors)


    def test_appendix_and_algorithm(self):
        source = f.ROOT / "blueprint/web"
        nodes = architect.tags(f.closure(f.group("foundations").impl))
        docs = sorted((f.ROOT / "docs/成果").glob("01_*/*/01.*.md"))
        with tempfile.TemporaryDirectory() as directory:
            web = Path(directory)
            for page in source.glob("*.html"):
                shutil.copyfile(page, web / page.name)
            for original, changed, message in [
                ('<h2 id="app-search"', '<h2 id="app-other"', "所属小节"),
                ("algorithm_thmwrapper", "definition_thmwrapper", "缺少正文 Algorithm"),
            ]:
                path = next(p for p in web.glob("sect*.html") if original in p.read_text(encoding="utf8"))
                text = path.read_text(encoding="utf8")
                path.write_text(text.replace(original, changed), encoding="utf8")
                errors = check(web, nodes, docs)
                self.assertTrue(any(message in e for e in errors), errors)
                path.write_text(text, encoding="utf8")


if __name__ == "__main__":
    unittest.main()
