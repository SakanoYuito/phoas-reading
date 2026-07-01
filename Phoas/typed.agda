module Phoas.Typed where

open import Data.Nat using (ℕ; zero; suc; _+_)
import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)
open import Data.Bool.Base using (Bool; true; false; T; _∧_; _∨_; not)


data Type : Set where
  TyB : Type
  Ty→ : Type → Type → Type

data Term(V : Type → Set) : Type → Set where
  Var : ∀ (τ : Type) → V τ → Term V τ
  Tru : Term V TyB
  Fls : Term V TyB
  App : ∀ (τ1 τ2 : Type)
      → Term V (Ty→ τ1 τ2)
      → Term V τ1
      → Term V τ2
  Abs : ∀ (τ1 τ2 : Type)
      → ((V τ1) → (Term V τ2))
      → Term V (Ty→ τ1 τ2)
 

