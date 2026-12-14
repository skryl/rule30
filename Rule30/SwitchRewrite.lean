import Rule30.SwitchEdit

/-!
The low cell is overwritten once more on its original ray. Except
at the all-zero triple, substituting its new value alone changes the
controller by exactly the same XOR difference. All later records
remain usable with their original data.
-/
namespace Rule30.Switch
open Diagonal.Packets
open Ground (right)
open Packet Plan.Packed
open Forward.Cert (edit edited)

def rewritten (a b z : Bool) := a ^^ (b || z)

def rewire (r : Row) (i : Int) (u : Bool) :=
  Forward.put (right r 1) (i-18) u

def updated (a b z e u : Bool) :=
  (e ^^ mux a b z) ^^ (u ^^ rewritten a b z)

/-- The low cell itself is a stored product target. -/
theorem toffoli (c d e x : Bool) :
    let p : Card := ⟨true,false,c,d,e⟩
    rewritten (bank p x) (select p x) (side p x) = (d ^^ (x && !c)) := by
  decide +revert +kernel

private theorem answer : ∀ e a b z u : Bool, ∀ v : Fin 4, (a || b || z)=true →
    let s := join 1 6 (reader e) (join 1 3 (triple a b z) v.val)
    agree 1 (evolve (edit (evolve s 1) 6 u) 4) (updated a b z e u).toNat=true := by
  decide +kernel

private theorem untouched_edge : ∀ e u : Bool, ∀ lo : Fin 4, ∀ hi : Fin 16,
    let s := join 1 (2+6) (join 1 2 lo.val (reader e)) hi.val
    agree 2 (evolve (edit (evolve s 1) 8 u) 4) (evolve s 5)=true := by
  decide +kernel

private theorem local_after {r : Row} {i : Int} {n a t m : Nat} (h : Has r i n a)
    (fit : m+2*t≤n) : Has (right r t) i m (evolve a t) :=
  convert h fit (by simp [agree])

variable {r q : Row} {i : Int} {a b z e : Bool}

theorem Mid.answer (h : Mid r i a b z e q) (nonzero : (a || b || z)=true)
    (u : Bool) : right (rewire r i u) 4 (i-24)=updated a b z e u := by
  obtain ⟨v,hv⟩ := packed r (i-18+↑(3:Nat)) 2
  have k := h.data.append hv
  rw [show i-18=i-24+↑(6:Nat) by omega] at k
  have w := local_after (h.load.append k) (t:=1) (m:=9) (by decide)
  have g := edited w 6 u
  rw [show i-24+↑(6:Nat)=i-18 by omega] at g
  have f := bit_at (convert g (by decide) (Switch.answer e a b z u v nonzero)) 0 (by decide)
  cases c : updated a b z e u <;> simpa [rewire,c] using f

theorem Mid.edge (h : Mid r i a b z e q) (u : Bool) :
    Same (right (rewire r i u) 4) (i-24) (right r 5) (i-24) := by
  intro j hj
  by_cases lt : j< -2
  · rw [show (5:Nat)=1+4 by decide,Ground.add r]
    apply Spatial.cone
    intro l hl
    rw [rewire,Forward.put,if_neg (by omega)]
  obtain ⟨lo,f⟩ := packed r (i-26) 2
  obtain ⟨hi,g⟩ := packed r (i-26+↑(2+6:Nat)) 4
  have m := h.load
  rw [show i-24=i-26+↑(2:Nat) by omega] at m
  have v := (f.append m).append g
  have w := local_after v (t:=1) (m:=10) (by decide)
  have u' := edited w 8 u
  rw [show i-26+↑(8:Nat)=i-18 by omega] at u'
  have s := convert u' (by decide) (untouched_edge e u lo hi)
  have a' := local_after v (t:=5) (m:=2) (by decide)
  let l := (j+2).toNat
  have hl : l<2 := by unfold l;omega
  have eq := (s l hl).symm.trans (a' l hl)
  rwa [show i-26+l=i-24+j by unfold l;omega] at eq

theorem Mid.rewritten (h : Mid r i a b z e q) (nonzero : (a || b || z)=true)
    (u : Bool) : Ready (right (rewire r i u) 4) (i-24) (updated a b z e u) q := by
  refine ⟨h.answer nonzero u,?_⟩
  intro j hj
  exact (h.edge u j hj).trans (h.finish.tape j hj)

end Rule30.Switch
