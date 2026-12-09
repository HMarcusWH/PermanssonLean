"""Run the installed finite structural-model checker on a registered design and dataset."""
from permansson_app.identification.checker import check, main

__all__ = ["check", "main"]

if __name__ == "__main__":
    main()
