import Rule30.WatchHeadSirenTiming

/-! All genuine issued flags lie on one geometric sequence of ages.
Unused ages on that sequence have the same low bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower
open Pulse (Word)
open CTS (Program)
open Ruler (frame)
open Watched.Control (ground field clock push column backward periodic)

open Plan (Target)
open Siren (target)
open CTS (next)
variable {p : Target} {w : Word} (m : Board p w)

def stock (p : Target) (w : Word) : Nat → Nat
  | 0 => w.length
  | i+1 => stock p w i+(Siren.Output p (current p w i)).length/4

theorem blocks (p : Target) (j : Nat) (b : Bool) :
    let v := production (target p).prog j b
    4*(v.length/4)=v.length := by
  rcases Siren.outputs p (phase (target p).prog j) b with e|⟨u,e⟩
  · dsimp only [production];rw [e];rfl
  dsimp only [production];rw [e,Siren.size];omega

theorem stores {i n : Nat} (a : m.Visit i n) :
    (current p w i).phase=phase (target p).prog (3*i) ∧
    m.deck.row n=m.panelOf.deck (3*i) (current p w i).tape ∧
    limit (3*i) (current p w i).tape=12*stock p w i := by
  induction a with
  | start =>
    refine ⟨?_,?_,?_⟩
    · apply Fin.ext;simp [current,Siren.after,iterateSource,Siren.start,CTS.initial,phase]
    · rw [m.deck.zero];exact m.start.symm
    change limit 0 (Siren.encode w)=12*w.length
    rw [limit,Siren.size];omega
  | @more i n l a h ih =>
    obtain ⟨f,g,z⟩ := ih
    have u : (current p w i).tape≠[] :=
      (m.steps _ _ (m.actual a).2).1.mp ⟨_,h⟩
    have e : current p w (i+1)=CTS.next (current p w i) := by
      rw [current,Siren.add];rfl
    rw [e,show 3*(i+1)=3*i+3 by omega,stock]
    cases c : current p w i with | mk m' t =>
      rw [c] at f g z u
      dsimp only at f g z u
      subst m'
      cases t with
      | nil => contradiction
      | cons b v =>
        rw [Mount.move,g,m.panelOf.move m.enabled] at h
        rw [m.deck.add,g,h,show m.deck.q=m.panelOf.q from rfl,m.panelOf.result]
        have hb := blocks p (3*i) b
        refine ⟨?_,?_,?_⟩
        · apply Fin.ext;exact rotation _ _
        · cases b <;> simp [CTS.next,production]
        dsimp only [production] at hb
        simp only [CTS.next,Siren.Output,limit,List.length_append,List.length_cons] at z ⊢
        cases b <;> simp at hb ⊢ <;> omega

theorem scale {i k t : Nat} (a : Issued m i k t) :
    k=12*stock p w i+4 := by
  obtain ⟨n,j,b,u,_,_,v,_,h,d,_,rfl,_,_⟩ := a
  obtain ⟨_,g,z⟩ := stores m v
  rw [h] at g z
  have l := age m.panelOf (g.symm.trans d)
  have e : rank (3*i) (b::u)=rank j (b::u) := Nat.succ.inj l
  have c : j=3*i := by rw [selected j (b::u),←e,←selected]
  rw [c]
  unfold limit at z ⊢
  rw [List.length_cons] at z
  omega

theorem schedule {i k t : Nat} (a : Issued m i k t) (b : m.sensor k t=false) :
    m.deck.E+t=2496*4096^(stock p w i) := by
  rw [(lowAge m a b).1,scale m a,Nat.pow_add,Nat.pow_mul]
  change 4096^(stock p w i)*16*156=2496*4096^(stock p w i)
  omega

theorem unqualified {k t : Nat} (e : m.deck.E+t=2^k*156) :
    m.sensor k t=false := by
  rw [Mount.sensor,←aligned m.deck]
  exact m.panelOf.active _ k 156 (by rw [show m.panelOf.E=0 from rfl,Nat.zero_add,e])

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower
