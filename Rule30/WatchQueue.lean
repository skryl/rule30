import Rule30.WatchRouter
import Rule30.WatchDispatch

/-!
After any programmed number of update pairs, test the routed bit.
On a negative result, load the mode into the ordinary accumulator.
The positive branch stops before any later instruction executes.
-/
namespace Rule30.Watched.Control.Store.Banks

def waitFor (n : Nat) (cs : List Nat) := hold (2*n) (passOn++hold 4 cs)
def recover (x n : Nat) := word (extract (later x n)) 4

theorem delay_cost (n : Nat) (cs : List Nat) :
    (plan (hold n cs)).length=4*n+(plan cs).length := by
  induction n with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih => rw [hold_succ,Replay.cost,ih];omega

theorem wait_cost (n : Nat) (cs : List Nat) :
    (plan (waitFor n cs)).length=8*n+50+(plan cs).length := by
  rw [waitFor,delay_cost,Replay.charge,pass_time,delay_cost]
  omega

variable {x : Nat} {m : Bool}

theorem exit_now (h : Tagged x m true) (n : Nat) (cs : List Nat) :
    First (launch (waitFor n cs) x) (8*n+26) := by
  obtain ⟨p,k⟩ := h.delay n (passOn++hold 4 cs)
  exact k.completes (detected p _)

theorem transfer (h : Tagged x m false) (n : Nat) (cs : List Nat) :
    Held (recover x n) m ∧
    Gap (launch (waitFor n cs) x) (8*n+50) (input cs (recover x n)) := by
  obtain ⟨p,k⟩ := h.delay n (passOn++hold 4 cs)
  obtain ⟨i,j⟩ := forwarded p (hold 4 cs)
  have t := loop cs (i.lock.live 4)
  refine ⟨⟨i.lock.forever 4,(parity i.lock 2).trans i.value⟩,?_⟩
  exact k.trans (j.trans t)

def start (a b : Bool) (n : Nat) (cs : List Nat) (w : Nat) :=
  begin a b (waitFor n cs) w

def leftOver (a b : Bool) (n w : Nat) := recover (routed a b w) n

theorem branch (a b : Bool) (n : Nat) (cs : List Nat) (w : Nat) :
    let s := start a b n cs w
    if a ^^ b then First s (6000+8*n+26)
    else Held (leftOver a b n w) (!a) ∧
      Gap s (6000+8*n+50) (input cs (leftOver a b n w)) := by
  obtain ⟨h,k⟩ := enter a b (waitFor n cs) w
  dsimp only
  cases e : a ^^ b <;> rw [e] at h
  · obtain ⟨u,v⟩ := transfer h n cs
    have t := k.trans v
    rw [←Nat.add_assoc] at t
    exact ⟨u,t⟩
  have t := k.completes (exit_now h n cs)
  rw [←Nat.add_assoc] at t
  exact t

theorem proceed (a b : Bool) (n : Nat) (cs : List Nat) (w : Nat) (e : (a ^^ b)=false) :
    Held (leftOver a b n w) (!a) ∧ Gap (start a b n cs w)
      (6000+8*n+50) (input cs (leftOver a b n w)) := by
  simpa only [e,Bool.false_eq_true,if_false] using branch a b n cs w

theorem rewrite (a b c : Bool) (n w : Nat) (cs : List Nat) (e : (a ^^ b)=false) :
    let s := start a b n (packet (.nand c)++cs) w
    let t := 6000+8*n+50
    run s t 2=(!a) ∧ run s t (-5)=c ∧
    run s (t+100) 2=(!(run s t 2 && run s t (-5))) ∧
    Gap s (t+100) (input cs (update (.nand c) (leftOver a b n w))) := by
  obtain ⟨h,k⟩ := proceed a b n (packet (.nand c)++cs) w e
  obtain ⟨u,v⟩ := apply_instruction (.nand c) cs h rfl
  dsimp only
  rw [(k.trans v).eq,k.eq,stored _ h,stored _ u,data]
  exact ⟨rfl,rfl,rfl,k.trans v⟩

theorem schedule (a b : Bool) (n : Nat) (ops : List Instruction) (w : Nat) :
    let s := start a b n (train ops probe) w
    if a ^^ b then First s (6000+8*n+26)
    else match verdict ops (!a) with
      | none => ¬ alarm.eventually s
      | some i => First s (6000+8*n+50+(100*i+1)) := by
  have t := branch a b n (train ops probe) w
  cases e : a ^^ b <;> rw [e] at t
  · obtain ⟨h,k⟩ := proceed a b n (train ops probe) w e
    have p := exact_time ops h
    cases z : verdict ops (!a) <;> rw [z] at p
    · exact mt k.eventual.mp p
    rename_i i
    exact k.completes (n:=100*i+1) p
  exact t

theorem aligned (a b : Bool) (n : Nat) (ops : List Instruction) (w i : Nat)
    (hi : 155*(611+4*n+10*ops.length)≤i) :
    start a b (5*n) (train ops probe) w (-↑i)=ground 0 i := by
  let c := Replay.Dual.setup a b++(switch++waitFor (5*n) (train ops probe))
  have d : (plan c).length=6110+40*n+100*ops.length := by
    unfold c
    rw [Replay.charge,Replay.Dual.setup_cost,Replay.charge,duration,wait_cost,
      Store.duration,show (plan probe).length=60 by decide]
    omega
  have hw : span (plan c)=155*(611+4*n+10*ops.length) := by rw [span,d];omega
  have f := fixed (plan c) (by omega) (i-span (plan c))
  rw [Nat.sub_add_cancel (by omega)] at f
  change input c w _=_
  rw [input,launch,left,f,←wall_read,←wall_read]
  unfold Period.read
  congr 1
  apply Fin.ext
  simp only [wall,List.length_ofFn]
  omega

end Rule30.Watched.Control.Store.Banks
