import Mathlib.Set

section Function
universe u v
variable {α β : Type _} (X Y Z: Type u)

def LeftInverse (g : β → α) (f : α → β) : Prop :=  g ∘ f = id
def RightInverse (g : β → α) (f : α → β) : Prop := LeftInverse f g
def HasLeftInverse (f : α → β) : Prop := ∃ finv : β → α, LeftInverse finv f
def HasRightInverse (f : α → β) : Prop := ∃ finv : β → α, RightInverse finv f

def Injective (f : α → β) : Prop :=
  ∀ ⦃a₁ a₂⦄, f a₁ = f a₂ → a₁ = a₂
def Surjective (f : α → β) : Prop :=
  ∀ y : β, ∃ x : α, f x = y
def Bijective (f : α → β) : Prop :=
  Injective f ∧ Surjective f
def Invertible (f : α → β) : Prop :=
  HasLeftInverse f ∧ HasRightInverse f

variable (f : X → Y)
theorem Ex1 (g : Y → X) (h : Y → X)(h₁ : LeftInverse g f) (h₂ : RightInverse h f) : g = h := by
  calc g = g ∘ id      := rfl
  _      = g ∘ f ∘ h   := by rw [<- h₂]
  _      = (g ∘ f) ∘ h := rfl
  _      = id ∘ h      := by rw [h₁]
  _      = h           := rfl

theorem LeftInverse.injective {g : Y → X} {f : X → Y} : LeftInverse g f → Injective f :=
  fun h a b faeqfb =>
  calc
    a = g (f a) := (h a).symm
    _ = g (f b) := (congr_arg g faeqfb)
    _ = b := h b

theorem Ex2a : (HasLeftInverse f) ↔ (Injective f) := by
  --unfold HasLeftInverse
  constructor
  exact fun h => Exists.elim h fun _finv inv => inv.injective




theorem Ex2b : (HasRightInverse f) ↔ (Surjective f) :=
  by sorry

theorem Ex3 : (Bijective f) ↔ (Invertible f) := by sorry

theorem Ex4 : X := by constructor
end Function

section Relation
universe v
variable {X : Sort v}
def Relation (p : X → X → Prop) : Prop := ∀⦃x y⦄, p x y

def Reflexive (p : X → X → Prop) : Prop := ∀x, p x x
def Transitive (p : X → X → Prop) : Prop := ∀⦃x y z⦄, p x y ∧ p y z → p x z
def Symmetric (p : X → X → Prop) : Prop := ∀⦃x y⦄, p x y → p y x
def Preorder (p : X → X → Prop) : Prop := Transitive p ∧ Reflexive p
def Equiv (p : X → X → Prop) : Prop := (Transitive p) ∧ (Reflexive p) ∧ (Symmetric p)

theorem symm_p_symm_p_op {p : X → X → Prop} (hp : Symmetric p) : Symmetric (fun x y => p y x) := by
  intro x y h
  exact hp h

theorem p_or_p_op_symm {p : X → X → Prop} : Symmetric (fun x y => p x y ∧ p y x) := by
  intro x y h
  exact ⟨h.right, h.left⟩


theorem Ex5a {p : X → X → Prop} (hp : Preorder p):
  Reflexive (fun x y => p x y ∧ p y x) := by
  intro x
  exact ⟨hp.right x, hp.right x⟩

theorem Ex5b {p : X → X → Prop} (hp : Preorder p):
  Symmetric (fun x y => p x y ∧ p y x) := by
  intro x y expr
  exact ⟨expr.right, expr.left⟩

theorem Ex5c {p : X → X → Prop} (hp : Preorder p):
  Transitive (fun x y => p x y ∧ p y x) := by
  intro x y z expr
  have p_trans := hp.left
  have pxz : p x z := by exact p_trans ⟨expr.left.left, expr.right.left⟩
  have pzx : p z x := by exact p_trans ⟨expr.right.right, expr.left.right⟩
  exact ⟨pxz, pzx⟩

theorem Ex5 {p : X → X → Prop} (hp : Preorder p):
  Equiv (fun x y => p x y ∧ p y x) := by
  exact ⟨Ex5c hp, ⟨Ex5a hp, Ex5b hp⟩⟩
end Relation
