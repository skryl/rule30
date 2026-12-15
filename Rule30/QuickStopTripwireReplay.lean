import Rule30.QuickStopTripwireAlarm

/-! A packed replay of complete laps. The theorem only uses the
eastern row and the verified eleven-tick control west of it. -/
namespace Rule30.Quick.Stop.Free.Tripwire

def Full (x : Row) (z : Nat) := ∀i : Nat,x (1+↑i)=z.testBit i
def roll (z : Nat) := Port.advance (Port.advance z)
def drive (z : Nat) := select (bits (2*z))
def again (z : Nat) := decide (drive z=.eleven)
def east (z : Nat) (j : Nat) := Nat.repeat roll j z

def check : Nat → Nat → Bool
  | 0,_ => true
  | j+1,z => again z && check j (roll z)

variable {x : Row} {z j k : Nat}

theorem Full.lowEq (h : Full x z) {n : Nat} (p : n≤36) : low x%2^n=z%2^n := by
  have e : low x%2^n=z%2^n := by
    apply Twenty.equal_mod
    intro i l
    rw [low_bit _ (by omega),h]
  exact e

theorem Full.pin (h : Full x z) {i : Nat} (p : 0<i) :
    Tripwire.pins x i=bits (2*z) i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  rw [Tripwire.pins,show ((k+1:Nat):Int)=1+↑k by omega,h,bits,
    show 2*z=z<<<1 by rw [Nat.shiftLeft_eq,Nat.mul_comm],
    Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and]
  rfl

theorem Full.selected (h : Full x z) : select (pins x)=drive z := by
  rw [drive,select,select,h.pin (by decide : 0<24),h.pin (by decide : 0<25),
    h.pin (by decide : 0<21)]

private theorem anchor : ∀ t : Fin 11, ∀ i : Fin (layer false t.val).size,
    1≤(layer false t.val).width ∧
      ((layer false t.val).get i.val).testBit 0=(0x7c3:Nat).testBit t.val := by
  decide +kernel

theorem Open.clock (a : Open x) {t : Nat} (l : t<11) :
    run x t 0=(0x7c3:Nat).testBit t := by
  have v := round a.1 (t:=t) (by rw [a.wait];exact Nat.le_of_lt l)
  rw [a.wait] at v
  obtain ⟨i,m⟩ := v.2
  obtain ⟨w,h⟩ := anchor ⟨t,l⟩ i
  change 1≤(layer false t).width at w
  rw [←m,←Agree.truncate _ _ 0 w,low_bit _ (by decide)] at h
  exact h

theorem Open.forward (a : Open x) (g : Full x z) {t : Nat} (l : t≤11) :
    Full (run x t) (Port.forward z t) := by
  induction t with
  | zero => exact g
  | succ t ih =>
    intro i
    have s : Port.Upper (run x t) (i+1+1) (Port.forward z t) := fun j _ => ih (by omega) j
    have v := s.step
    rw [a.clock l] at v
    exact v _ (by omega)

theorem Displays.lap (a : Displays x .one) (g : Full x z) (p : again z=true) :
    Displays (run x 22) .one ∧ Full (run x 22) (roll z) := by
  have e : advance .one (pins x)=.eleven :=
    g.selected.trans (of_decide_eq_true p)
  have u := a.next (by rw [e];decide)
  rw [e] at u
  rw [show 22=11+11 by decide,run_add]
  exact ⟨u.next (by simp [advance]),u.1.forward (t:=11) (a.1.forward g (by decide)) (by decide)⟩

theorem east_next (z j : Nat) : east z (j+1)=east (roll z) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg roll ih

theorem checked (a : Displays x .one) (g : Full x z) (p : check j z=true) :
    (∀i<j,stop x i=false) ∧ Displays (row x (2*j)) .one ∧
    Full (row x (2*j)) (east z j) := by
  induction j generalizing x z with
  | zero => exact ⟨fun i l => by omega,a,g⟩
  | succ j ih =>
    rw [check,Bool.and_eq_true] at p
    obtain ⟨s,r⟩ := a.lap g p.1
    obtain ⟨q,v,w⟩ := ih s r p.2
    have h (i : Nat) : row x (2*(i+1))=row (run x 22) (2*i) := by
      rw [row,row,←run_add,show 11*(2*(i+1))=22+11*(2*i) by omega]
    rw [h,east_next]
    refine ⟨?_,v,w⟩
    intro i l
    cases i with
    | zero =>
      have e : choice x 0=.eleven := g.selected.trans (of_decide_eq_true p.1)
      rw [stop,e];decide
    | succ i =>
      rw [stop,choice,h]
      exact q i (by omega)

theorem checkedBoard (a : Board x) (g : Full x z) (p : check j z=true)
    (d : east z j%2^31=0x2432328e) :
    (∀i<j,stop x i=false) ∧ Board (row x (2*j)) ∧ Full (row x (2*j)) (east z j) := by
  obtain ⟨v,h,r⟩ := checked a.starts.1 g p
  exact ⟨v,⟨h.1.1.1,(r.lowEq (by decide)).trans d⟩,r⟩

theorem checkedStop (a : Board x) (g : Full x z) (p : check j z=true)
    (d : drive (east z j)=.ten) :
    First (stop x) j ∧ choice x j=.ten ∧ loss x j=22*j+54 := by
  obtain ⟨v,_,r⟩ := checked a.starts.1 g p
  have e : choice x j=.ten := r.selected.trans d
  exact ⟨⟨by rw [stop,e];decide,v⟩,e,by rw [loss,empty,e,show countdown .ten=3 by decide];omega⟩

end Rule30.Quick.Stop.Free.Tripwire
