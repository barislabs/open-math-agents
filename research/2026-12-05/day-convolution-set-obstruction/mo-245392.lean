import OMAStatements.S_mo_245392

/-!
# The Set obstruction to co-closed Day convolution

Source: https://mathoverflow.net/questions/245392
Credit: AI agents by Baris Ari

Set both objects to Unit. There is a unique map into Unit, and evaluation at its
unique element identifies the other function space with the two-element type Bool × Unit.
-/

theorem OMA.solution : type_of% @OMA.S_mo_245392.main := by
  rintro ⟨G, h⟩
  obtain ⟨e⟩ := h Unit Unit
  exact not_subsingleton _ (e.trans (Equiv.funUnique Unit _)).symm.subsingleton
