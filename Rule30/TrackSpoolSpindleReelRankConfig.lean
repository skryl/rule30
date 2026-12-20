import Rule30.TrackSpoolSpindleReelRankPass

/-!
Read complete tapes with raw phase pilots. A command starts and ends at
phase zero on the compiler domain. The low-to-high change occurs at a
fixed turn given by the command width. The first command's two pilot
signals supply the same phase values to the second pass.
-/
namespace Rule30.TrackSpool.Spindle.Reel.Rank
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
open Pass (depth retained)
open Burst (took)
set_option maxHeartbeats 4500000
set_option maxRecDepth 3500

def Width (u : Word) (n : Nat) := ∃k,u.length%2^(k+2)=2^k ∧ n=k+1

structure Valid (P w : Word) (ns : List Nat) (n t : Nat) : Prop where
  first : Width w n
  frame : Fits ns (took n 0 w)
  second : Width (generated P n w) t
  multiple : 2^(t+1)∣P.length

variable {P w : Word} {D : Plan} {x : Row} {n k t : Nat} {ns : List Nat}

theorem Width.depth_eq (h : Width w n) : depth w=n := by
  obtain ⟨k,l,rfl⟩ := h
  rw [depth,Switch.Command.exactDepth l]

theorem Width.shape (h : Width w n) :
    ∃k m,n=k+1 ∧ w.length=2^k*(2*(2*m)+1) := by
  obtain ⟨k,l,e⟩ := h
  let m := w.length/2^(k+2)
  have a : 2^(k+2)*m+2^k=w.length := by rw [←l];exact Nat.div_add_mod _ _
  exact ⟨k,m,e,by rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,←Nat.mul_assoc,
    ←Nat.pow_succ,←Nat.pow_succ,a]⟩

theorem Width.positive (h : Width w n) : 0<w.length := by
  obtain ⟨k,l,_⟩ := h
  have g := Nat.mod_le w.length (2^(k+2))
  rw [l] at g
  exact Nat.lt_of_lt_of_le (Nat.two_pow_pos _) g

theorem Width.turn (h : Width w n) (P : Word) :
    Switch.round P w n=(true,retained n 0 w) ∧
    Switch.round P w (n+1)=(false,generated P n w) := by
  obtain ⟨k,m,rfl,l⟩ := h.shape
  obtain ⟨a,_,e⟩ := Burst.highTurn P l
  rw [decide_eq_false (by omega)] at e
  rw [generated,Burst.chosen]
  exact ⟨a,e⟩

theorem Width.phases (h : Width w n) (b : Bank x P n D w) :
    phaseX P x n D.width n w.length=true ∧ phaseZ P x n D.width w.length=false := by
  obtain ⟨k,m,rfl,l⟩ := h.shape
  obtain ⟨a,_,e⟩ := Burst.highPhases P l
  rw [decide_eq_false (by omega)] at e
  rw [b.xPhase (Nat.le_refl _),b.zPhase]
  exact ⟨a,e⟩

def phase (P : Word) (x : Row) (n m c k t : Nat) :=
  if k=t then phaseX P x n m n c else phaseZ P x n m c

def write (P : Word) (x : Row) (n m c k t : Nat) : Switch.Config P :=
  ⟨Weave.slot (phase P x n m c k t),
    gather (if k=t then highY P x n m t else lowY P x n m k) 0 c⟩
def returned (P : Word) (x : Row) (n m c k t : Nat) : Switch.Config P :=
  ⟨Weave.slot (phase P x n m c (k+1) t),
    gather (if k=t then highX P x n m t else lowX P x n m k) 0 c⟩

theorem early (h : Bank x P n (plan P ns n t) w) (e : Valid P w ns n t) (l : k<t) :
    let m := (plan P ns n t).width
    let c := Switch.source P (generated P n w)
    write P x n m w.length k t=Code.epoch c (2*k+1) ∧
    returned P x n m w.length k t=Code.epoch c (2*k+2) := by
  obtain ⟨p,q⟩ := e.first.phases h
  have a := e.second.depth_eq
  have u : k<depth (generated P n w) := by omega
  obtain ⟨v,r⟩ := Pass.aligned e.second.positive u
  have div := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show k+1≤t+1 by omega)) e.multiple
  obtain ⟨y,z⟩ := turn h l e.frame div
  let S := generated P n w
  have g := Switch.epoch P S k true
  have f := Switch.epoch P S (k+1) false
  have d : Switch.round P S (k+1)=(decide (k+1=t),retained (k+1) 0 S) := by
    by_cases o : k+1=t
    · rw [decide_eq_true o,o];exact (e.second.turn P).1
    obtain ⟨b,c⟩ := Pass.aligned e.second.positive (show k+1<depth S by unfold S;omega)
    rw [decide_eq_false o]
    exact Pass.round P c
  rw [Pass.round P r] at g
  rw [d,Nat.mul_succ,Bool.toNat_false,Nat.add_zero] at f
  have b : phase P x n (plan P ns n t).width w.length (k+1) t=decide (k+1=t) := by
    rw [phase,p,q];by_cases d : k+1=t <;> simp [d]
  dsimp only
  rw [write,returned,b,phase,if_neg (by omega),q,if_neg (by omega),if_neg (by omega),
    plan,y,z,←Spindle.records P]
  exact ⟨g.symm,f.symm⟩

theorem late (h : Bank x P n (plan P ns n t) w) (e : Valid P w ns n t) :
    let m := (plan P ns n t).width
    let c := Switch.source P (generated P n w)
    write P x n m w.length t t=Code.epoch c (2*t+1) ∧
    returned P x n m w.length t t=Code.epoch c (2*t+2) := by
  obtain ⟨p,q⟩ := e.first.phases h
  obtain ⟨y,z⟩ := last h e.frame e.multiple
  obtain ⟨a,b⟩ := e.second.turn P
  have g := Switch.epoch P (generated P n w) t true
  have f := Switch.epoch P (generated P n w) (t+1) false
  rw [a] at g
  rw [b,Nat.mul_succ,Bool.toNat_false,Nat.add_zero] at f
  dsimp only
  rw [write,returned,phase,phase,if_pos rfl,if_pos rfl,if_pos rfl,if_neg (by omega),p,q,
    y,z,Burst.emitted]
  refine ⟨g.symm,?_⟩
  rw [f]
  change _=({phase:=Weave.slot false,tape:=Weave.input (generated P t (generated P n w))} : Switch.Config P)
  simp only [generated,Weave.input,List.flatMap_assoc]
  rfl

end Rule30.TrackSpool.Spindle.Reel.Rank
