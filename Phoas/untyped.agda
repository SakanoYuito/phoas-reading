module Phoas.Untyped where

open import Data.Nat using (ℕ; zero; suc; _+_)
import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)
open import Data.Bool.Base using (Bool; true; false; T; _∧_; _∨_; not)

data Term(V : Set) : Set where
  Var : V → Term V
  App : Term V → Term V → Term V
  Abs : (V → Term V) → Term V

TermClosed : Set₁
TermClosed = ∀ (V : Set) → Term V

Term1 : Set₁
Term1 = ∀ (V : Set) → V → Term V

-- λx. x
id : TermClosed
id V = Abs (λ x → Var x)

-- λx. id x
applyId : TermClosed
applyId V = Abs (λ x → App (id V) (Var x))

-- λx. x x
selfApply : TermClosed
selfApply V = Abs (λ x → App (Var x) (Var x))

-- counting variable
numVars : Term ⊤ → ℕ
numVars (Var x) = 1
numVars (App t1 t2) = numVars t1 + numVars t2
numVars (Abs f) = numVars (f tt)

_ : numVars (id ⊤) ≡ 1
_ = refl

-- η-reducibility
canEta' : Term Bool → Bool
canEta' (Var b) = b
canEta' (App t1 t2) = canEta' t1 ∧ canEta' t2
canEta' (Abs f) = canEta' (f true)

canEta : Term Bool → Bool
canEta (Abs f) with (f false)
... | Var _ = false
... | Abs _ = false
... | App t1 (Var false) = canEta' t1
... | App t1 (Var true) = false
... | App f _ = false
canEta (Var _) = false
canEta (App _ _) = false

_ : canEta (applyId Bool) ≡ true
_ = refl

_ : canEta (selfApply Bool) ≡ false
_ = refl

-- λx. f x
example1 : Term1
example1 V f = Abs (λ x → App (Var f) (Var x))

-- substitution
subst : ∀ {V : Set} → Term (Term V) → Term V
subst (Var t) = t
subst (App t1 t2) = App (subst t1) (subst t2)
subst (Abs f) = Abs (λ x → subst (f (Var x)))

test1 : ∀ (V : Set) → subst (example1 (Term V) (id V))
  ≡ Abs (λ x → App (Abs (λ y → Var y)) (Var x))
test1 V = refl
