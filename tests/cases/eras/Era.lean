prelude

set_option autoImplicit false
set_option genCtorIdx false
set_option backward.linearNoConfusionType false

universe u

unsafe axiom lcErased : Type
unsafe axiom lcAny : Type

noncomputable section

inductive Eq {α : Sort u} : α → α → Prop
  | refl (a : α) : Eq a a

inductive Nat
  | zero
  | succ (n : Nat)

class OfNat (α : Type u) (_ : Nat) where
  ofNat : α

instance instOfNatNat (n : Nat) : OfNat Nat n := ⟨n⟩

structure String where
  data : Nat

structure Pair (α β : Type u) where
  fst : α
  snd : β

inductive List (α : Type u)
  | nil
  | cons (head : α) (tail : List α)

inductive Tree
  | node (children : List Tree)

def small : Nat := 42

def big : Nat := 123456789012345678901234567890

def huge : Nat := 340282366920938463463374607431768211456

def greeting : String := "héllo\n\"world\""

theorem small_eq : Eq small small := Eq.refl small

end
