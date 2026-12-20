import Rule30.TrackSpoolSpindleBurstPhase

/-!
For every nonempty literal word and every payload P, the first high
substitution and its read pass are included. This is a finite trace.
All slots are literal except for vacant tags, removed by the observer.
The high outputs are serialized at fixed dates and the observer
concatenates them in lane order.
-/
namespace Rule30.TrackSpool.Spindle.Burst
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Pass (retained depth)
set_option maxHeartbeats 4500000
set_option maxRecDepth 3000

def lowX (P : Word) (x : Row) (n c k : Nat) : Switch.Config P :=
  ⟨Weave.slot (phaseX P x n k c),Xword P x (span P n) n k c⟩
def lowY (P : Word) (x : Row) (n c k : Nat) : Switch.Config P :=
  ⟨Weave.slot (phaseY P x n k c),Yword P x (span P n) n k c⟩
def highY (P : Word) (x : Row) (n c : Nat) : Switch.Config P :=
  ⟨Weave.slot (phaseY P x n n c),onY P x (span P n) n c⟩
def highZ (P : Word) (x : Row) (n c : Nat) : Switch.Config P :=
  ⟨Weave.slot (phaseZ P x n c),onZ P x (span P n) n c⟩

def observe (P : Word) (x : Row) (n c i : Nat) : Switch.Config P :=
  if i=2*n+2 then highZ P x n c else
  if i=2*n+1 then highY P x n c else
  if i%2=0 then lowX P x n c (i/2) else lowY P x n c (i/2)
def seed (P w : Word) := row P (depth w) w
def limit (w : Word) := 2*depth w+2

variable {w : Word} {i n k m h : Nat}

theorem early (P : Word) (u : k<n) (l : w.length=2^k*m) :
    let y := row P n w
    let c := Switch.source P w
    lowX P y n w.length k=Code.epoch c (2*k) ∧
      lowY P y n w.length k=Code.epoch c (2*k+1) := by
  obtain ⟨a,b,_⟩ := phases P u l
  have t := (mounted P n w).1
  have g := Switch.epoch P w k false
  have q := Switch.epoch P w k true
  rw [Pass.round _ l] at g q
  dsimp only
  rw [lowX,lowY,a,b,t.bytes (Nat.le_of_lt u),t.records u,←Spindle.records P]
  exact ⟨g.symm,q.symm⟩

theorem emitted (P v : Word) : v.flatMap (capture P)=
    Weave.middle (v.flatMap ((Track.machine P).compile.write true)) := by
  induction v with
  | nil => rfl
  | cons a w ih =>
    rw [List.flatMap_cons,writing,ih,List.flatMap_cons,Weave.middle,Weave.middle,
      Weave.middle,List.flatMap_append]

theorem highTurn (P : Word) (l : w.length=2^h*(2*m+1)) :
    let n := h+1
    let v := retained n 0 w
    Switch.round P w n=(true,v) ∧ v.length=m+1 ∧
    Switch.round P w (n+1)=(decide ((m+1)%2=0),(Track.thin v.tail).flatMap (Track.emit P)) := by
  have q := Pass.sizeRetained h _ _ l
  have a : Switch.round P w (h+1)=(true,retained (h+1) 0 w) := by
    change (Track.machine P).turn (Switch.round P w h)=_
    rw [Pass.round _ l,Track.halve,q,decide_eq_true (by omega),Pass.turn]
  have e : (retained (h+1) 0 w).length=m+1 := by
    rw [Pass.turn,Track.thin_length,q]
    omega
  refine ⟨a,e,?_⟩
  change (Track.machine P).turn (Switch.round P w (h+1))=_
  rw [a,Track.substitute,e]

theorem final (P : Word) (l : w.length=2^h*(2*m+1)) :
    let n := h+1
    let y := row P n w
    let c := Switch.source P w
    lowX P y n w.length n=Code.epoch c (2*n) ∧
      highY P y n w.length=Code.epoch c (2*n+1) ∧
      highZ P y n w.length=Code.epoch c (2*n+2) := by
  obtain ⟨a,b,c⟩ := highPhases P l
  obtain ⟨u,_,v⟩ := highTurn P l
  have t := (mounted P (h+1) w).1
  have g := Switch.epoch P w (h+1) false
  have q := Switch.epoch P w (h+1) true
  have z := Switch.epoch P w (h+1+1) false
  rw [u] at g q
  rw [v,Nat.mul_succ] at z
  dsimp only
  rw [lowX,highY,highZ,a,b,c,t.bytes (Nat.le_refl _),t.write,emitted,Burst.next t]
  exact ⟨g.symm,q.symm,z.symm⟩

theorem through (P : Word) (l : 0<w.length) (u : i≤limit w) :
    let c := Switch.source P w
    observe P (seed P w) (depth w) w.length i=
      iterateSource CTS.next c (Code.elapsed c i) := by
  have g := Switch.shape l
  unfold Switch.full at g
  obtain ⟨a,b,c⟩ := final P g
  unfold limit at u
  dsimp only
  rw [Code.source,observe]
  by_cases r : i=2*depth w+2
  · rw [if_pos r,r];exact c
  rw [if_neg r]
  by_cases q : i=2*depth w+1
  · rw [if_pos q,q];exact b
  rw [if_neg q]
  by_cases d : i=2*depth w
  · rw [if_pos (by omega),show i/2=depth w by omega,d];exact a
  have p : i/2<depth w := by omega
  obtain ⟨v,t⟩ := Pass.aligned l p
  obtain ⟨y,z⟩ := early P p t
  split
  · exact y.trans (congrArg (Code.epoch _) (by omega))
  exact z.trans (congrArg (Code.epoch _) (by omega))

theorem fixed (w : Word) (l : 0<w.length) (u : i≤limit w) :
    observe Track.Fixed.P (seed Track.Fixed.P w) (depth w) w.length i=actual w i :=
  through _ l u

end Rule30.TrackSpool.Spindle.Burst
