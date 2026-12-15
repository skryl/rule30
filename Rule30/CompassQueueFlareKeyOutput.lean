import Rule30.CompassQueueFlareKeyGuard

/-! Three ordinary ticks turn the key into a Flare socket. One data
bit determines the output, with polarity set by the key and completely
arbitrary continuation beyond that bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Key
open Center (word_bit)
open Center.Reverse (word short)

def tap (n : Nat) := address n+17

def model (b d : Bool) : Row := fun i =>
  if i<0 then bit (37+i) else if i<17 then (label (index b)).testBit i.toNat else d

private theorem table : ∀ b d : Bool,
    (∀ i : Fin 10,run (model b d) 3 (↑i.val-3)=bit (18+(↑i.val-10))) ∧
    (∀ i : Fin 7,run (model b d) 3 (7+↑i.val)=(48:Nat).testBit i.val) ∧
    run (model b d) 3 14=(d ^^ b) := by decide +kernel

variable {x : Row} {n t : Nat} {b : Bool}

theorem base (h : Open x n b) : Base x (address n) 37 := by
  have g := h.1
  rw [show phase (index b)=37 by cases b <;> rfl] at g
  exact g

theorem close (h : Open x n b) (t : Nat) (i : Int) (l : i+↑t≤17) :
    run x t (address n+i)=run (model b (x (tap n))) t i := by
  induction t generalizing i with
  | zero =>
    rw [run,run,model]
    split
    · rw [base h _ (by omega),show 37+(address n+i-address n)=37+i by omega]
    split
    · rw [←h.2,word_bit _ _ (by omega),show (i.toNat:Int)=i by omega]
    rw [show i=17 by omega,tap]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,show address n+i-1=address n+(i-1) by omega,
      show address n+i+1=address n+(i+1) by omega,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem socket (h : Open x n b) :
    Socket (run x 3) (n+1) ∧ run x 3 (terminal (n+1))=(x (tap n) ^^ b) := by
  obtain ⟨l,w,s⟩ := table b (x (tap n))
  have a : gate (n+1)=address n+7 := by unfold address;omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    by_cases g : i+↑(3:Nat)<address n
    · rw [(base h).below _ _ g]
      exact same (by omega)
    let k : Fin 10 := ⟨(i-address n+3).toNat,by omega⟩
    have r : (k.val:Int)=i-address n+3 := by dsimp [k];omega
    have p := close h 3 (↑k.val-3) (by omega)
    rw [show address n+(↑k.val-3)=i by omega,l] at p
    rw [p,show 18+((k.val:Int)-10)=18+(i-gate (n+1)) by omega]
  · apply Nat.eq_of_testBit_eq
    intro i
    by_cases g : i<7
    · rw [word_bit _ _ g,a,Int.add_assoc,close h 3 _ (by omega)]
      exact w ⟨i,g⟩
    have r := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt g)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) r),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 48<2^7) r)]
  rw [terminal,a,show address n+7+7=address n+14 by omega,close h 3 _ (by decide),s]

theorem wait (h : Open x n b) (u : Nat) (l : u<3) : ¬lit (run x u) := by
  have f : Base (run x u) (address n-↑u) (37+38*↑u) := by
    intro i hi
    rw [(base h).below _ _ (by omega)]
    congr 1
    omega
  exact f.quiet (by unfold address gate;omega) (by unfold address gate;omega)

theorem before (z : begins x) (h : Open (run x t) n b)
    (u : Nat) (l : u<t+3) : ¬lit (run x u) := by
  by_cases g : u≤t
  · exact (clear z h g).1
  rw [show u=t+(u-t) by omega,run_add]
  exact wait h _ (by omega)

theorem sent (z : begins x) (h : Open (run x t) n b) (f : run x t (tap n)=b) :
    first x (t+3+26*(n+2)) := by
  apply first.shift _ (before z h)
  rw [run_add]
  exact (socket h).1.sent (by rw [(socket h).2,f,Bool.xor_self])

theorem exact (z : begins x) (h : Open (run x t) n b) :
    rings x ↔ run x t (tap n)=b := by
  constructor
  · rintro ⟨u,v⟩
    by_cases g : u<t+3
    · exact False.elim (before z h u g v)
    have f : rings (run (run x t) 3) :=
      ⟨u-(t+3),by rw [←run_add,←run_add,←Nat.add_assoc,Nat.add_sub_of_le (by omega)];exact v⟩
    have e := (socket h).1.exact.mp f
    rw [(socket h).2] at e
    exact (show ∀ a b : Bool,(a ^^ b)=false → a=b by decide) _ _ e
  exact fun g => (sent z h g).rings

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Key
