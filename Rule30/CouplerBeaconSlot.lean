import Rule30.CouplerBeacon

/-! Every legal first frame produces a common literal bit.
The bit is present even if the command halts. -/
namespace Rule30.Coupler.Beacon
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track
set_option maxHeartbeats 390000
set_option maxRecDepth 7000
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)

private theorem joins {v : Word} {j : Nat} {b : Bool} (h : v[j]?=some b) (w : Word) :
    (v++w)[j]?=some b := by
  have g : j<v.length := by
    apply Nat.lt_of_not_le;intro e
    rw [List.getElem?_eq_none (by omega)] at h
    contradiction
  rw [List.getElem?_append_left g,h]

theorem high {l : Lane} {s : Sym α} (d : ok c l s=true) :
    (a.tape c [true] (expand c (a.extra c) l s))[slot a]?=some true := by
  by_cases g : s=.junk
  · subst s
    rw [expand,Alphabet.tape_junk]
    change (List.replicate (a.room c l) true)[slot a]?=_
    simp [List.getElem?_replicate,room a c l]
  have e : expand c (a.extra c) l s =
      (parts c l s).1 :: (List.replicate (a.extra c l s) .junk ++ (parts c l s).2) := by
    cases s <;> first | contradiction | rfl
  rw [e,Alphabet.tape_cons,Alphabet.tape_append,Alphabet.tape_junk]
  have z : (a.block c [true] (parts c l s).1).length=slot a := firstWidth a c l s
  rw [List.getElem?_append_right (Nat.le_of_eq z),z,Nat.sub_self]
  apply joins
  simp [List.getElem?_replicate,extra a c l g d]

theorem symbol {l : Lane} {s : Sym α} (d : ok c l s=true) :
    (pick (l.stride a.B) (l.offset a.B) (a.block c (a.program c) s))[slot a]?=some (live l) := by
  cases e : live l with
  | true => rw [a.filled c d e,high a c d]
  | false =>
    rw [a.read_block c d]
    unfold Alphabet.payload
    rw [e,if_neg (by decide),←Z_add,←Z_add]
    have := room a c l
    simp [Z,List.getElem?_replicate,show slot a<a.front l s+a.room c l+a.back c l s by omega]

theorem signal {l : Lane} {v t : List (Sym α)} (r : Trace c (a.extra c) l v t) :
    (a.scan c l v)[slot a]?=some (live l) := by
  cases r with
  | @last l h =>
    rw [Alphabet.scan,Alphabet.raw,Alphabet.tape,List.flatMap_singleton]
    exact symbol a c (by rcases h with rfl|rfl|rfl <;> rfl)
  | cons d _ =>
    rw [a.split_scan c _ d]
    exact joins (symbol a c (legal_ok d)) _

end Rule30.Coupler.Beacon
