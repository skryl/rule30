import Rule30.ForwardLoomLensEvents

/-! The guard length equals the physical contact time.
Both branches have the same detector geometry and full silence
until the positive branch gives a single report. -/
namespace Rule30.SparseTag.Ratio.Lens
open ForwardLoom.Balance (Station exchange)
open ForwardLoom.Escort (Gate)
open ForwardLoom.Scale (detector flips stop)
open ForwardLoom.Weave (trials score)

variable (n : Nat) (b : Bool)

def delayTime := stop (station n).tape (station n).threshold
def relay := (station n).ticks+delayTime n+612
def report := relay n+612

theorem shape :
    let s := station n
    trials s.tape=2*s.reserve+1 ∧ flips s.tape=0 ∧ s.threshold=s.reserve := by
  dsimp only
  have g (w : ForwardLoom.Weave.Script) (k : Nat) :
      flips (ForwardLoom.Escort.guard k w)=flips w := by
    induction k with
    | zero => rfl
    | succ k h => exact h
  refine ⟨?_,?_,Nat.zero_add _⟩
  · rw [Station.tape,(ForwardLoom.Escort.balance _ true _).2,Gate.program,literal,
      ForwardLoom.Escort.adjust,if_pos rfl]
    rfl
  rw [Station.tape,g,Gate.program,literal,ForwardLoom.Escort.adjust,if_pos rfl];rfl

private theorem arithmetic (x : Int) (t u v w R : Nat)
    (a : x=1165+24732*↑u+288*↑v)
    (b : t=1085+80163*u+954*v+4203*w)
    (c : u=2*R+1 ∧ v=0 ∧ w=R) :
    x=1165+24732*↑(2*R+1:Nat) ∧ t=1085+80163*(2*R+1)+4203*R := by omega

private theorem layout (s : Station) (h : trials s.tape=2*s.reserve+1 ∧
    flips s.tape=0 ∧ s.threshold=s.reserve) :
    s.point=1165+24732*↑(2*s.reserve+1:Nat) ∧
    stop s.tape s.threshold=1085+80163*(2*s.reserve+1)+4203*s.reserve := by
  have e := ForwardLoom.Scale.layout s.tape s.threshold
  exact arithmetic _ _ _ _ _ _ e.1 e.2.1 h

theorem geometry :
    let R := (station n).ticks
    (station n).point=1165+24732*↑(2*R+1:Nat) ∧
    delayTime n=1085+80163*(2*R+1)+4203*R :=
  layout (station n) (shape n)

theorem margin :
    ForwardLoom.Weave.score (station n).tape (run (start n b) (station n).ticks (station n).point)=
      (station n).threshold+b.toNat := by
  rw [pin,(station n).value,literal,(shape n).2.2]
  congr 1
  change ForwardLoom.Weave.score [some true] (b==true)=b.toNat
  cases b <;> decide

theorem edge : run (start n b) (relay n) 612=b := by
  rw [relay,Nat.add_assoc,run_add,start,delayTime]
  have fwd := ((station n).installed (entry n b)).edge rfl
  rw [Bool.eq_iff_iff,fwd (by rw [←Station.point,←start,margin];omega),←Station.point,
    ←start,margin]
  cases b <;> simp

theorem exact (t : Nat) :
    detector.fires (run (start n b) t) ↔ t=report n ∧ b=true := by
  let u := (station n).ticks
  by_cases f : t≤u
  · have a : ¬detector.fires (run (start n b) t) :=
      (station n).before ((station n).source (entry n b)) f
    have g : u<report n := by unfold report relay u;omega
    simp [a,show t≠report n by omega]
  have fwd := ((station n).installed (entry n b)).late rfl
    (by rw [←Station.point,←start,margin];omega) (t-u)
  rw [←Station.point,←start,margin,←run_add,
    show (station n).ticks+(t-u)=t from Nat.add_sub_of_le (by omega : u≤t)] at fwd
  rw [fwd,report,relay,delayTime]
  unfold u at f
  cases b <;> simp <;> omega

theorem conclude (t : Nat) :
    let r := (station n).point
    let T := (station n).ticks
    let x := run (start n b) T
    detector.fires (run (start n b) t) ↔ t=report n ∧ lit x r := by
  dsimp only
  rw [exact,(contact n b).2]

theorem route (t : Nat) :
    let c := clock n b
    let s := station n
    let high := run c.x s.ticks s.point
    c.tap (3*index n+1)+↑s.ticks=s.point ∧
    run c.x s.ticks (s.point-1)=false ∧
    run c.x (relay n) 612=high ∧
    (detector.fires (run c.x t) ↔ t=report n ∧ high=true) ∧
    (detector.eventually (edit n b) ↔ high=false) := by
  dsimp only
  rw [(actual n b).1,pin]
  exact ⟨(actual n b).2.1,(contact n b).1,edge n b,exact n b t,intervention n b⟩

end Rule30.SparseTag.Ratio.Lens
