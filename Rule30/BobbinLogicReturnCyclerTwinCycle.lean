import Rule30.BobbinLogicReturnCyclerTwinCheck

/-!
If one fixed finite control family passes the local tests then it
can be reused without a horizon. Only the digit classes 0, 1 and 2
are needed for two-symbol Turing tapes. Existence of such a family
does not follow from the separate finite-horizon constructions.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin
open Action (act below)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 18000

def Low (r : Digit) := r.val<3

theorem Low.legal {r : Digit} (e : Low r) : Legal r := Nat.lt_trans e (by decide)

variable {σ : Type} (code : σ → Digit → Op) (f : σ → Digit → σ)
    (side : σ → Bool) (c : σ → Control)

def Certified :=
  ∀s r, Low r → side (f s r)=(!side s) ∧ Check (side s) (code s r) r (c s) (c (f s r))

variable {code f side c} {s u : σ} {n y j m t : Nat} {rs : List Digit} {w : Tape}

theorem Certified.through (a : Certified code f side c)
    (g : Stack.Same w (plan (side s) (c s) n y))
    (h : Walk code f s n y rs u j m t) (l : ∀r∈rs, Low r) :
    ∃ v, turns (board w) t=board v ∧ Stack.Same v (plan (side u) (c u) j m) := by
  induction h generalizing w with
  | stop s n y => exact ⟨w,rfl,g⟩
  | @next s u x y j m t r rs e h ih =>
    obtain ⟨i,d⟩ := a s r (l r (List.mem_cons_self ..))
    have b : act w (marker r (code s r))=close r (code s r) :=
      (g _).trans (d.1.sends e x y).1
    have z := (g.sectionAt (marker r (code s r))).trans
      (Normal.same (((exact e).mp d).2 x y))
    rw [turns.add,(display b e).1]
    rw [←i] at z
    exact ih z (fun k v => l k (List.mem_cons_of_mem _ v))

theorem Certified.binary {x : Nat} {r : Digit} (a : Certified code f side c)
    (h : Walk code f s n y rs u (25*x+r.val) m t) (l : ∀d∈rs, Low d) (e : Low r) :
    let i := input (side s) (c s) n y
    (line source i (stamp i (t+43)))[2]?=some (code u r).showBit := by
  obtain ⟨v,b,z⟩ := a.through (Stack.Same.refl _) h l
  have q : act v (marker r (code u r))=close r (code u r) :=
    (z _).trans ((a u r e).2.1.sends e.legal x m).1
  dsimp only
  rw [show t+43=(t+42)+1 from rfl,stamp,produced,Fifo.exact,input,Energy.install,
    turns.add _ t 42,←board,b,(display q e.legal).2]
  exact lit _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin
