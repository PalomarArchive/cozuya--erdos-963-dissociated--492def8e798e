module

public import Mathlib

/-! Compatibility imports for the pinned problem file. These attributes are metadata. -/

public meta section

open Lean

initialize registerBuiltinAttribute {
  name := `category
  descr := "Formal Conjectures category metadata"
  add := fun _ _ _ => pure ()
}

initialize registerBuiltinAttribute {
  name := `question
  descr := "Formal Conjectures question metadata"
  add := fun _ _ _ => pure ()
}

initialize registerBuiltinAttribute {
  name := `AMS
  descr := "Formal Conjectures subject classification metadata"
  add := fun _ _ _ => pure ()
}

syntax (name := category) "category" ("API" <|> ("research" ("open" <|> "solved"))) : attr
syntax (name := question) "question" (ident)? : attr
syntax (name := AMS) "AMS" num+ : attr
