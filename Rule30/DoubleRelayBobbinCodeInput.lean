import Rule30.DoubleRelayBobbinCodeRun

/-! Explicit binary X/Y compilation, with a bound linear in the
encoded queue. Every source command and every generation has a
counterpart on this one unmodified Bobbin run. -/
namespace Rule30.DoubleRelay.Bobbin.Code
open ForwardLoom.Bobbin
open ForwardLoom.Bobbin.Fifo
open HiddenTile.Ivy.Fifo (Word line)
open CTS (Program Config)
set_option Elab.async false

variable {p : Program} {key : Key p} {align : Alignment p} {c : Config p} {q : Digit}

def payload (key : Key p) (c : Config p) (q : Digit) : State :=
  ⟨q,encode key c.phase c.tape⟩
def bits (key : Key p) (c : Config p) (q : Digit) : Word :=
  steer 1 q (encode key c.phase c.tape)
def compile (key : Key p) (c : Config p) (q : Digit) : Word :=
  load (bits key c q)
def delay (key : Key p) (c : Config p) (q : Digit) := 10*(bits key c q).length+1

theorem costBound (key : Key p) (c : Config p) (q : Digit) :
    (compile key c q).length≤25*(encode key c.phase c.tape).length+21 := by
  rw [compile,load.length,bits]
  have a := cost 1 q (encode key c.phase c.tape)
  omega

theorem started (key : Key p) (c : Config p) (q : Digit) :
    read (compile key c q) (delay key c q)=payload key c q :=
  reach (payload key c q)

theorem initial (key : Key p) (c : Config p) (q : Digit) :
    turns (scan 0 (compile key c q)) 2=payload key c q := by
  rw [compile,transduction,bits,chosen]
  rfl

theorem atGeneration (v : Valid key align) (a : align (rear c) q) (n : Nat) :
    let w := compile key c q
    Holds key align (epoch c n) (read w (stamp w (2+n))) := by
  dsimp only
  rw [Fifo.exact,turns.add,initial]
  exact epochs v ⟨rfl,a⟩ n

private theorem first {w : Word} {i : Digit} (g : (scan i w).ones≠[]) :
    ∃m y,w=zeros m++true::y := by
  induction w generalizing i with
  | nil => exact False.elim (g rfl)
  | cons b w ih =>
    cases b
    · obtain ⟨m,y,e⟩ := ih (i:=i+1) g
      exact ⟨m+1,y,by rw [e];rfl⟩
    exact ⟨0,w,rfl⟩

theorem popAt (w : Word) (t : Nat) :
    ∃u,t≤u ∧ read w u=pop (read w t) ∧ ((read w t).ones≠[] → t<u) := by
  by_cases e : (read w t).ones=[]
  · refine ⟨t,Nat.le_refl _,?_,fun h => False.elim (h e)⟩
    rw [pop,e]
  obtain ⟨m,y,d⟩ := first e
  exact ⟨t+m+1,by omega,(Fifo.advance d).2.2,fun _ => by omega⟩

theorem atCommand (v : Valid key align) (a : align (rear c) q) (n : Nat) :
    ∃t,delay key c q≤t ∧ Holds key align (iterateSource CTS.next c n)
      (read (compile key c q) t) := by
  let w := compile key c q
  have z (m : Nat) : ∃t,delay key c q≤t ∧ read w t=advance (payload key c q) m := by
    induction m with
    | zero => exact ⟨_,Nat.le_refl _,started _ _ _⟩
    | succ m ih =>
      obtain ⟨t,l,e⟩ := ih
      obtain ⟨u,r,h,_⟩ := popAt w t
      exact ⟨u,Nat.le_trans l r,by rw [h,e,sum];rfl⟩
  obtain ⟨t,l,e⟩ := z (commands key c n)
  refine ⟨t,l,?_⟩
  rw [show read (compile key c q) t=advance (payload key c q) (commands key c n) from e]
  exact run v ⟨rfl,a⟩ n

theorem equivalent (v : Valid key align) (a : align (rear c) q) :
    Halts CTS.next CTS.halted c ↔
      Halts CTS.next CTS.halted (CTS.initial ForwardLoom.Bobbin.source (compile key c q)) := by
  change _ ↔ ∃t,line ForwardLoom.Bobbin.source (compile key c q) t=[]
  rw [Fifo.halt]
  have h : Holds key align c (payload key c q) := ⟨rfl,a⟩
  rw [drain v h,←initial]
  constructor
  · rintro ⟨n,e⟩
    exact ⟨2+n,by rw [turns.add];exact e⟩
  rintro ⟨n,e⟩
  have z (s : State) (a : s.ones=[]) : (turns s 2).ones=[] := by
    rw [turns,turns,turns,turn,turn,a,send.nil]
    exact rfl
  exact ⟨n,by rw [←turns.add,Nat.add_comm,turns.add];exact z _ e⟩

end Rule30.DoubleRelay.Bobbin.Code
