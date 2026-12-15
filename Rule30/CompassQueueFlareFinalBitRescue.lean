import Rule30.CompassQueueFlareFinalBitEdit
import Rule30.CompassQueueFlareColumnHistory

/-!
Rescue the singleton by changing site 10. In the two-change
experiment the emitted pair was damaged four ticks earlier. With
either origin, the rescue protects the column permanently.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FinalBit
open Column
open Cut.Double (testAt)
open Bell.Crest.Scan.Relay (Contact)
open Center.Reverse (word)
set_option Elab.async false

def retake (d k : Nat) := Copy.flip (run (edit d k) 4) 10
def saved (d k t : Nat) :=
  if t<testAt (k+1) then sample d k t else run (retake d k) (t-testAt (k+1)) 2

variable {d k t : Nat} {x : Row} {b : Bool}

theorem arriving (h : Contact x b) :
    x 12=b ∧ run x 1 10=false ∧ run x 1 11=b ∧ run x 2 10=b := by
  have p := Cut.panelContact h
  refine ⟨h.raw,p.1,?_,p.2.2.2.2⟩
  rw [run,run,Rule30.step,Cut.openWest h _ (by decide),Cut.openWest h _ (by decide),
    show (11:Int)+1=12 by decide,h.raw]
  cases b <;> decide

theorem path (d : Nat) (b : Bool) :
    let t := testAt (rounds d)
    let x := board d b
    run x (t-2) 12=b ∧ run x (t-1) 10=false ∧ run x (t-1) 11=b ∧ run x t 10=b := by
  have h := (Cut.Double.signal (form d b) (before d b (rounds d) (fun _ => Nat.le_refl _))).1
  have u := (singleton d b).2.2
  dsimp only at u ⊢
  rw [row,←Cut.Double.trialTime,run_add] at u
  have f := arriving h
  rw [f.2.2.2] at u
  rw [row,←Cut.Double.trialTime,Nat.add_sub_cancel,Nat.add_sub_assoc (by decide),run_add,run_add]
  exact ⟨f.1.trans u,f.2.1,f.2.2.1.trans u,f.2.2.2.trans u⟩

private theorem fragment (d k : Nat) {a : Int} {n : Nat} (h : a+↑n+2≤123) :
    word (run (edit d k) 2) a n=word (run alteredWall 2) a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [word,word,localRun _ _ _ (by omega),ih (by omega)]

theorem retakeEq (d k : Nat) : retake d k=Cut.cut (run (edit d k) 2) false := by
  rw [Cut.cut,←run_add]
  rfl

theorem locked (d k : Nat) : Cut.Locked (run (retake d k) 7) 6 := by
  have p := reached d k
  have w := (Cut.flipBit p.1 false 15).after 7 (m:=26) (by decide)
  rw [fragment _ _ (by decide),show word (run alteredWall 2) 9 15=25664 by decide +kernel] at w
  rw [retakeEq]
  constructor
  · intro i l
    by_cases u : i<0
    · rw [Cut.baseRun (Cut.west p false) 7 _ (by
        rw [show Cut.pin false=10 by decide];omega)]
      exact same (by unfold Cut.pin Cut.lag;dsimp;omega)
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i=↑j := ⟨i.toNat,by omega⟩
    have e : ∀ m : Fin 6, (Packet.evolve (Cut.switched false 25664) 7).testBit (11+m.val)=
        bit (18+39*↑(6:Nat)+(↑m.val-6)) := by decide +kernel
    have q := w (11+j) (by omega)
    rw [show -20+↑(Cut.lag false)+↑(7:Nat)+↑(11+j:Nat)=(j:Int) by
      rw [show Cut.lag false=2 by decide];omega] at q
    exact q.symm.trans (e ⟨j,by omega⟩)
  rw [Cut.chip w (r:=17) (by decide) (by decide)]
  decide +kernel

theorem afterRescue (h : Contact x false)
    (p : Cut.Locked (run (Cut.cut x false) 7) 6) (k t : Nat) :
    run (Cut.cut x false) t 2=Heartbeat.high 0 (testAt k+t) := by
  unfold Heartbeat.high idle
  by_cases l : t<7
  · rw [Cut.baseRun (Cut.west h false) t _ (by rw [show Cut.pin false=10 by decide];omega)]
    exact same (by unfold Cut.pin Cut.lag Column.offset site testAt;dsimp;omega)
  have a := (p.keep (by decide) (t-7)).1 2 (by decide)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at a
  rw [a]
  exact same (by unfold Column.offset site testAt;omega)

theorem compensated (d k t : Nat) : saved d k t=run (board d true) t 2 := by
  rw [intact,saved]
  split
  · exact (spectrum d k).1 _ (by unfold pulse;omega)
  have p := locked d k
  rw [retakeEq] at p
  rw [retakeEq,afterRescue (reached d k) p (k+1),Nat.add_sub_of_le (by omega)]

theorem veto (d t : Nat) :
    sampled (board d false) (testAt (rounds d)) t=run (board d true) t 2 := by
  have w := (Heartbeat.clock (armed ..) (firstAlarm d)).2.1
  have p := (Cut.Double.signal (form d false)
    (before d false (rounds d) (fun _ => Nat.le_refl _))).2.2 (positive d).2.1.2
  rw [finish,sync] at w
  rw [intact,sampled]
  split
  · exact w _ (by unfold pulse;omega)
  have u := afterRescue (Cut.contact p) (Cut.lock p) (rounds d) (t-testAt (rounds d))
  rw [Nat.add_sub_of_le (by omega)] at u
  rw [after,row,←Cut.Double.trialTime,run_add,Cut.Double.trialTime]
  exact u

theorem causal (h : rounds d≤k) :
    let w := input d true
    let n := 6*k+4
    let s := replace (state w n)
    let T := stamp (n+3)
    (state w n).tape=[true,false,true] ∧
    writes w n=writes w (6*k+3)++[false,true] ∧
    (iterateSource CTS.next s 2).tape=[false] ∧
    swapHead (iterateSource CTS.next s 2)=state w (n+2) ∧
    CTS.halted (iterateSource CTS.next s 3) ∧
    run (edit d k) 4 10=false ∧ retake d k 10=true ∧
    (∀ t<T,sample d k t=run (board d true) t 2) ∧
    sample d k T=false ∧ run (board d true) T 2=true ∧
    (∀ t,saved d k t=run (board d true) t 2) := by
  have p := pending h
  have a := (arriving (reached d k)).2.2.2
  rw [←run_add] at a
  have f : run (edit d k) 4 10=false := a
  refine ⟨p.1,p.2.1,?_,?_,p.2.2.2.1,f,?_,p.2.2.2.2.1,p.2.2.2.2.2.1,
    p.2.2.2.2.2.2,compensated d k⟩
  · dsimp only;rw [advance (live h)];rfl
  · dsimp only;rw [advance (live h),show 6*k+4+2=6*k+6 by omega,advance (live h)];rfl
  rw [retake,Copy.flip,if_pos rfl,f];rfl

theorem matched (d : Nat) :
    let k := rounds d
    let T := stamp (finish d)
    board d false=Copy.flip (board d true) (cell d) ∧
    (∀ t≤T,sample d (k-1) t=run (board d false) t 2) ∧
    (∀ t,sampled (board d false) (testAt k) t=run (board d true) t 2) ∧
    Heartbeat.breaks (board d false) T ∧ Exhaust (input d false) (finish d) := by
  refine ⟨one d,?_,veto d,missed d,exhaust d⟩
  have s := spectrum d (rounds d-1)
  rw [Nat.sub_add_cancel (by have := growth d;omega),←sync] at s
  have q := Heartbeat.clock (armed ..) (firstAlarm d)
  intro t l
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · exact s.2.2.1.trans q.2.2.2.symm
  exact (s.1 t l).trans (q.2.1 t l).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.FinalBit
