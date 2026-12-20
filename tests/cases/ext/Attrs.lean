/-! Declarations for the extension readers. -/

namespace Attrs

/-- A point. -/
structure Point where
  x : Nat
  y : Nat

structure Point3 extends Point where
  z : Nat

class Default (α : Type) (β : outParam Type) where
  default : α → β

instance (priority := low) inst : Default Nat Nat := ⟨id⟩

scoped instance scopedInst : Default Bool Nat := ⟨fun _ => 0⟩

/-- Twice `n`. -/
@[reducible, inline] protected def double (n : Nat) : Nat := n + n

@[irreducible] def secret : Nat := 7

@[simp] theorem double_zero : Attrs.double 0 = 0 := rfl

@[simp ↓ high] theorem zero_add' (n : Nat) : 0 + n = n := Nat.zero_add n

@[simp] def one : Nat := 1

@[deprecated Attrs.double (since := "2026-01-01")] def twice := Attrs.double

@[extern "attrs_ffi"] opaque ffi : Nat → Nat

@[implemented_by ffi] def slow (n : Nat) : Nat := n

noncomputable def choice : Nat := Classical.choice ⟨0⟩

end Attrs
