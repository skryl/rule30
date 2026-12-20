import Rule30.LampStopSpoolAlarm

/-!
On the last three ordinary ticks before the alarm relay takes its
input, a physical bit is written, cleared, and read back from its
complement at the neighboring site. Every boundary mode outside
the constant final lane is allowed in the local history check.
-/
namespace Rule30.LampStop.Spool
open TrackSpool.Cross
open RingScan (Carry)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 5000

variable {x : Row} {r d s : Nat} {z f : Int} {p : Bool} {bs : Word}

def flank (p : Bool) : Word := [true,!p,true,false,!p,p,true]

private theorem table (p : Bool) (a b c : Carry) :
    ((cross [a,b,c] (localWord p true)).2).drop 28=flank p := by
  cases p <;> cases a <;> cases b <;> cases c <;> decide +kernel

private theorem cone (h : Live x (s+3) z p r [true]) :
    view x s (start z r-28) 7=flank p := by
  have e := block x s (start z r) 3 35
  rw [(parts h).1] at e
  have u : (view x s (start z r) 35).drop 28=flank p := by
    have eq := congrArg Prod.snd e
    dsimp only at eq
    rw [←eq]
    exact table p _ _ _
  have g := @List.drop_left Bool (view x s (start z r) 28) (view x s (start z r-↑(28:Nat)) 7)
  rw [length] at g
  rw [show 35=28+7 by decide,collect,g] at u
  exact u

def onset (x : Row) (f : Int) (p : Bool) :=
  x (f-3)=true ∧ x (f-2)=p ∧ x (f-1)=(!p) ∧ x f=false ∧
  x (f+1)=true ∧ x (f+2)=(!p) ∧ x (f+3)=true

def stored (x : Row) (f : Int) (p : Bool) :=
  x (f-2)=false ∧ x (f-1)=true ∧ x f=p ∧ x (f+1)=true ∧ x (f+2)=false

def reset (x : Row) (f : Int) (p : Bool) :=
  x (f-1)=true ∧ x f=false ∧ x (f+1)=(!p)

theorem generate (h : onset x f p) : stored (step x) f p := by
  obtain ⟨a,b,c,d,e,g,i⟩ := h
  simp only [stored,step,show f-2-1=f-3 by omega,show f-2+1=f-1 by omega,
    show f-1-1=f-2 by omega,show f-1+1=f by omega,show f+1-1=f by omega,
    show f+1+1=f+2 by omega,show f+2-1=f+1 by omega,show f+2+1=f+3 by omega,
    a,b,c,d,e,g,i]
  cases p <;> decide

theorem clear (h : stored x f p) : reset (step x) f p := by
  obtain ⟨a,b,c,d,e⟩ := h
  simp only [reset,step,show f-1-1=f-2 by omega,show f-1+1=f by omega,
    show f+1-1=f by omega,show f+1+1=f+2 by omega,a,b,c,d,e]
  cases p <;> decide

theorem recover (h : reset x f p) : step x f=p := by
  rw [step,h.1,h.2.1,h.2.2]
  cases p <;> decide

theorem initial (r d : Nat) (bs : Word) (l : order r bs≤d) :
    onset (run (board r d bs) (time d-3)) (mouth (time d)) (even bs) := by
  have u := finalLane r d bs l
  have v := later d
  have w : 3≤time d := by have := Nat.two_pow_pos d;omega
  have a := cone (s:=time d-3) (by
    rw [Nat.sub_add_cancel w]
    exact u : Live (template r d bs) (time d-3+3) (edge r d bs-↑(pitch r*bs.length))
      (even bs) r [true])
  have e : start (edge r d bs-↑(pitch r*bs.length)) r-28=ray (time d)+6 :=
    by have := tap r d bs;omega
  rw [e] at a
  have bit (j : Nat) (m : j<7) : (flank (even bs))[j]?=
      some (run (board r d bs) (time d-3) (mouth (time d)+3-↑j)) := by
    rw [←a,look _ _ _ _ _ m,←intact _ (time d) _ (by omega),raw,
      show ray (time d)+6-↑j+↑(time d-3:Nat)=mouth (time d)+3-↑j by unfold ray;omega]
    rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show mouth (time d)-3=mouth (time d)+3-↑(6:Nat) by omega]
    exact Option.some.inj (bit 6 (by decide)).symm
  · rw [show mouth (time d)-2=mouth (time d)+3-↑(5:Nat) by omega]
    exact Option.some.inj (bit 5 (by decide)).symm
  · rw [show mouth (time d)-1=mouth (time d)+3-↑(4:Nat) by omega]
    exact Option.some.inj (bit 4 (by decide)).symm
  · have f := bit 3 (by decide)
    rw [show mouth (time d)+3-↑(3:Nat)=mouth (time d) by omega] at f
    exact Option.some.inj f.symm
  · rw [show mouth (time d)+1=mouth (time d)+3-↑(2:Nat) by omega]
    exact Option.some.inj (bit 2 (by decide)).symm
  · rw [show mouth (time d)+2=mouth (time d)+3-↑(1:Nat) by omega]
    exact Option.some.inj (bit 1 (by decide)).symm
  have f := bit 0 (by decide)
  rw [Int.natCast_zero,Int.sub_zero] at f
  exact Option.some.inj f.symm

theorem memory (r d : Nat) (bs : Word) (l : order r bs≤d) :
    let x := board r d bs
    let t := time d
    let f := mouth t
    run x (t-3) f=false ∧ stored (run x (t-2)) f (even bs) ∧
    reset (run x (t-1)) f (even bs) ∧ run x t f=even bs := by
  have h := initial r d bs l
  have v := later d
  have w : 3≤time d := by have := Nat.two_pow_pos d;omega
  have p := generate h
  rw [←run,Nat.succ_eq_add_one,show time d-3+1=time d-2 by omega] at p
  have m := clear p
  rw [←run,Nat.succ_eq_add_one,show time d-2+1=time d-1 by omega] at m
  have b := recover m
  rw [←run,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)] at b
  exact ⟨h.2.2.2.1,p,m,b⟩

end Rule30.LampStop.Spool
