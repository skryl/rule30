import Rule30.TagRelayApexBobbinNandSim

/-! A common observation schedule for every ordinary command through
the first empty tape. The decoder itself needs neither a clock nor
the input word. All of its data come from two short intervals. -/
namespace Rule30.TagRelay.Apex.Bobbin.Nand
open HiddenTile.Ivy.Fifo (Word config line)
open ForwardLoom.Bobbin (source)
open Plan.Packed (pack_bit)
set_option maxHeartbeats 3000000

def start : Nat → Nat
  | 0 => 0
  | n+1 => 466+visit*n

def duration : Nat → Nat
  | 0 => 466
  | _+1 => visit

def time (m : Nat) := start (m/5)+m%5

theorem stepTime (n : Nat) : start (n+1)=start n+duration n := by
  cases n with
  | zero => rfl
  | succ n => rw [start,start,duration,Nat.mul_succ,Nat.add_assoc]

theorem strict (m : Nat) : time m<time (m+1) := by
  by_cases l : m%5=4
  · rw [time,time,show (m+1)/5=m/5+1 by omega,stepTime]
    have u : 5≤duration (m/5) := by cases m/5 <;> rw [duration] <;> decide
    omega
  rw [time,time,show (m+1)/5=m/5 by omega]
  omega

private theorem resume {u w : Word} {n : Nat}
    (h : config source u n=CTS.initial source w) (j : Nat) :
    config source u (n+j)=config source w j := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Nat.add_succ,config.succ,ih,config.succ]

variable {x y : Row} {a b : Bool}

theorem blocks (g : Dock x a b) (n : Nat) (h : ∀r,r<5*n → line source (initial a b) r≠[]) :
    ∃w,config source (initial a b) (5*n)=CTS.initial source w ∧
      Frame (run x (start n)) w (duration n) := by
  induction n with
  | zero => exact ⟨_,rfl,.opening g⟩
  | succ n ih =>
    obtain ⟨w,p,f⟩ := ih (fun r l => h _ (by omega))
    have z : w≠zeros := by
      intro u
      apply h (5*n+2) (by omega)
      rw [line,resume p]
      exact (f.endAt 2).mpr ⟨u,by decide⟩
    obtain ⟨v,e,k⟩ := f.continue z
    rw [Nat.mul_succ,resume p,stepTime,run_add]
    exact ⟨v,e,k⟩

theorem command (g : Dock x a b) (m : Nat) (l : ∀r,r<m → line source (initial a b) r≠[]) :
    simulation.Rel (config source (initial a b) m) (run x (time m)) := by
  obtain ⟨w,p,f⟩ := blocks g (m/5) (fun r q => l _ (by omega))
  have d : config source (initial a b) m=config source w (m%5) := by
    have e := resume p (m%5)
    rwa [show 5*(m/5)+m%5=m by omega] at e
  refine ⟨run x (start (m/5)),w,_,⟨m%5,by omega⟩,f,d,run_add _ _ _,?_⟩
  intro z
  dsimp only
  by_cases t : m%5≤2
  · exact t
  apply False.elim
  apply l (5*(m/5)+2) (by omega)
  rw [line,resume p]
  exact (f.endAt 2).mpr ⟨z,by decide⟩

theorem exact (g : Dock x a b) (m : Nat) (l : ∀r,r<m → line source (initial a b) r≠[]) :
    decode (run x (time m))=config source (initial a b) m ∧
    (detector.fires (run x (time m)) ↔ line source (initial a b) m=[]) :=
  ⟨readout (command g m l),tells (command g m l)⟩

private theorem agree {k : Int} {n : Nat}
    (h : ∀j : Int,k≤j → j<k+↑n → x j=y j) : window x k n=window y k n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [window,window,pack_bit,pack_bit]
  by_cases a : j<n
  · rw [h _ (by omega) (by omega)]
  simp [a]

theorem local_read (s : ∀j : Int,2≤j → j≤15 → x j=y j)
    (p : ∀j : Int,200≤j → j≤209 → x j=y j) : decode x=decode y := by
  have q : window (run x 2) 4 10=window (run y 2) 4 10 := by
    apply agree
    intro j l u
    apply light_cone
    intro k a b
    exact s k (by omega) (by omega)
  have d (j : Fin 5) : window x (200+↑j.val) 6=window y (200+↑j.val) 6 :=
    agree (fun i l u => p _ (by omega) (by omega))
  unfold decode
  rw [q]
  simp only [d]

end Rule30.TagRelay.Apex.Bobbin.Nand
