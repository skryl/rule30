import Rule30.PentaTollSwiftWakeAdderChange

/-!
The moving half-adder. At each turn the control and the upper cell
first produce the complemented sum. The cell at 116 emits the sum
and the next local triple 1, sum, NOT C gives the carry. A second
copy of the sum sits immediately beside that carry.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder
open Carrier
set_option Elab.async false
set_option maxHeartbeats 2400000

def trial (s t : Nat) (f g : Bool) : Check := ⟨s,t+1,f,g⟩

def Gate (x : Nat → Row) (t : Nat) (b c f g : Bool) :=
  let u := c ^^ f
  let v := b ^^ g
  let sum := v ^^ u
  x t 91=b ∧ x t 112=b ∧ x t 113=false ∧ x t 114=(!u) ∧
  ray (x t) 1 114=(!(b ^^ u)) ∧ x (t+1) 114=(!sum) ∧
  x (t+2) 115=true ∧ x (t+2) 116=sum ∧ x (t+2) 117=(!u) ∧
  x (t+3) 116=sum ∧ x (t+3) 117=(v && u) ∧ x (t+4) 114=(!sum)

theorem copy (b c : Bool) (q : Check) (p : 610<q.early) (v : 610<q.late)
    {t : Nat} (l : 610≤t) :
    path b c q (t+1) 116=(!path b c q t 114) ∧
    path b c q (t+1) 117=(!(path b c q t 116 || path b c q t 117)) := by
  have g := (latch b c q p v l).2
  rw [once,once]
  change (localRule _ (path b c q t 115) _ ^^ false)=_ ∧
    (localRule (path b c q t 115) _ _ ^^ false)=_
  rw [g]
  simp [localRule]

theorem transfer (b c : Bool) (n : Nat) :
    let t := originTime n
    let x := ray (input b c)
    x (t+1) 114=(!(b ^^ c)) ∧ x (t+2) 114=(!(b ^^ c)) ∧ x (t+4) 114=(!(b ^^ c)) := by
  let t := originTime n
  let x := ray (input b c)
  have z (k : Nat) : x (t+k) 113=false := (walls b c (by unfold t originTime;omega)).1
  have step (k : Nat) : x (t+k+1) 114=(x (t+k) 112 ^^ x (t+k) 114) := by
    change ray _ _ _=_
    rw [advance]
    change localRule (x (t+k) 112) (x (t+k) 113) (x (t+k) 114)=_
    rw [z]
    rfl
  obtain ⟨_,_,_,_,a,e,d,h,i⟩ := positions b c n
  change x (t+1) 114=_ ∧ x (t+2) 114=_ ∧ x (t+4) 114=_
  have r : x (t+1) 114=(!(b ^^ c)) := by
    have f := step 0
    change x (t+1) 114=(x t 112 ^^ x t 114) at f
    rw [f,show x t 112=b from a,show x t 114=(!c) from e]
    cases b <;> cases c <;> decide
  have w : x (t+2) 114=(!(b ^^ c)) := by
    rw [show t+2=t+1+1 by omega,step,show x (t+1) 112=false from d,r]
    simp
  refine ⟨r,w,?_⟩
  rw [show t+4=t+3+1 by omega,step,show x (t+3) 112=(!b) from i,
    show t+3=t+2+1 by omega,step,show x (t+2) 112=(!b) from h,w]
  cases b <;> cases c <;> decide

theorem gate (b c f g : Bool) (n s : Nat) (p : 610<s) (u : s<originTime n) :
    let t := originTime n
    Gate (path b c (trial s t f g)) t b c f g := by
  let t := originTime n
  let q := trial s t f g
  let x := path b c q
  have a : 610<q.early := p
  have v : 610<q.late := by unfold q trial t originTime;dsimp;omega
  have lo : 610<t := by unfold t originTime;omega
  change s<t at u
  have prior (k : Nat) (l : s≤k) (r : k≤t) : q.phase k=f := by
    simp [q,trial,Check.phase,l,show ¬t+1≤k by omega]
  have after (k : Nat) (l : t<k) : q.phase k=(f ^^ g) := by
    simp [q,trial,Check.phase,show s≤k by omega,show t+1≤k by omega]
  obtain ⟨_,_,m,w,y,r,_,_,_⟩ := positions b c n
  obtain ⟨j,h,i⟩ := transfer b c n
  let X := ray (input b c)
  have z (k : Nat) (l : 610≤k) : x k 114=(X k 114 ^^ q.phase k) :=
    (latch b c q a v l).1
  have j0 : x (t-1) 114=(c ^^ f) := by rw [z _ (by omega),prior _ (by omega) (by omega),show X (t-1) 114=c from m]
  have j1 : x t 114=(!(c ^^ f)) := by
    rw [z _ (by omega),prior _ (by omega) (by omega),show X t 114=(!c) from r]
    cases c <;> cases f <;> decide
  have eq : ((!(b ^^ c)) ^^ (f ^^ g))=(!((b ^^ g) ^^ (c ^^ f))) := by
    cases b <;> cases c <;> cases f <;> cases g <;> decide
  have j2 : x (t+1) 114=(!((b ^^ g) ^^ (c ^^ f))) := by
    rw [z _ (by omega),after _ (by omega),show X (t+1) 114=(!(b ^^ c)) from j,eq]
  have j3 : x (t+2) 114=(!((b ^^ g) ^^ (c ^^ f))) := by
    rw [z _ (by omega),after _ (by omega),show X (t+2) 114=(!(b ^^ c)) from h,eq]
  have j4 : x (t+4) 114=(!((b ^^ g) ^^ (c ^^ f))) := by
    rw [z _ (by omega),after _ (by omega),show X (t+4) 114=(!(b ^^ c)) from i,eq]
  have L : x t 112=b := (west _ _ _ t 112 (by decide)).trans y
  have M : x t 113=false := (west _ _ _ t 113 (by decide)).trans (walls _ _ (by omega)).1
  have R : ray (x t) 1 114=(!(b ^^ (c ^^ f))) := by
    rw [show 1=0+1 by decide,advance,origin]
    change localRule (x t 112) (x t 113) (x t 114)=_
    rw [L,M,j1]
    cases b <;> cases c <;> cases f <;> decide
  have N (k : Nat) (l : 610≤k) : x (k+1) 116=(!x k 114) ∧
      x (k+1) 117=(!(x k 116 || x k 117)) := copy b c q a v l
  have F0 : x t 116=(!(c ^^ f)) := by
    have p0 := (N (t-1) (by omega)).1
    rwa [show t-1+1=t by omega,j0] at p0
  have F1 : x (t+1) 116=(c ^^ f) := by rw [(N t (by omega)).1,j1,Bool.not_not]
  have F2 : x (t+2) 116=((b ^^ g) ^^ (c ^^ f)) := by rw [(N (t+1) (by omega)).1,j2,Bool.not_not]
  have F3 : x (t+3) 116=((b ^^ g) ^^ (c ^^ f)) := by rw [(N (t+2) (by omega)).1,j3,Bool.not_not]
  have G2 : x (t+2) 117=(!(c ^^ f)) := by
    rw [(N (t+1) (by omega)).2,(N t (by omega)).2,F0,F1]
    exact (show ∀ a b : Bool,(!(a || !(!a || b)))=(!a) by decide) _ _
  have G3 : x (t+3) 117=((b ^^ g) && (c ^^ f)) := by
    rw [(N (t+2) (by omega)).2,F2,G2]
    exact (show ∀ a b : Bool,(!((a ^^ b) || !b))=(a && b) by decide) _ _
  exact ⟨(west _ _ _ t 91 (by decide)).trans w,L,M,j1,R,j2,
    (latch b c q a v (by omega : 610≤t+2)).2,F2,G2,F3,G3,j4⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder
