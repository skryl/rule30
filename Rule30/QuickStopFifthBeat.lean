import Rule30.QuickStopExchange
import Rule30.QuickStopAlarm

/-! The period-eleven word at site 5 has no three consecutive
lows. Its first omitted high completes exactly three such lows,
one tick after the single-cell exchange point at site 4. -/
namespace Rule30.Quick.Stop.Fifth

def idle (t : Nat) := (0x726:Nat).testBit (t%11)

def loss (x : Row) (t : Nat) :=
  11≤t ∧ run x (t-11) 5=true ∧ run x t 5=false

def mark (x : Row) (t : Nat) :=
  2≤t ∧ run x (t-2) 5=false ∧ run x (t-1) 5=false ∧ run x t 5=false

theorem period (t : Nat) : idle (t+11)=idle t := by
  unfold idle;rw [show (t+11)%11=t%11 by omega]

theorem minimal (j : Nat) (l : 0<j) (e : j<11) : ∃ i,i<11 ∧ idle i≠idle (i+j) := by
  have v : ∀ d : Fin 11,0<d.val → ¬∀ i : Fin 11,idle i.val=idle (i.val+d.val) := by
    unfold idle
    decide +kernel
  apply Classical.byContradiction
  intro h
  exact v ⟨j,e⟩ l (fun i => Classical.byContradiction (fun u => h ⟨_,i.isLt,u⟩))

theorem absent (t : Nat) :
    ¬(idle t=false ∧ idle (t+1)=false ∧ idle (t+2)=false) := by
  have v : ∀ d : Fin 11,¬(idle d.val=false ∧ idle (d.val+1)=false ∧ idle (d.val+2)=false) := by
    unfold idle
    decide +kernel
  have a := v ⟨t%11,by omega⟩
  simp only [idle,Nat.mod_mod,show (t%11+1)%11=(t+1)%11 by omega,
    show (t%11+2)%11=(t+2)%11 by omega] at a
  exact a

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000 in
theorem fifth : ∀ b : Bool, ∀ d : Fin 11,
    5≤(layer false b d.val).width ∧
    ∀ j : Fin (layer false b d.val).size,
    ((layer false b d.val).get j.val).testBit 4=
      (if b then (0x426:Nat) else 0x726).testBit d.val := by decide +kernel

variable {p : Stream} {x : Row} {k t : Nat}

theorem layerAt (h : Installed p x) (k t : Nat) (l : t≤11) :
    (layer (memory p k) (p k) t).Holds (low (run x (11*k+t))) := by
  have g := h.aligned k
  rw [←cycle,feed] at g
  have v (j : Nat) (e : j≤11) :
      Ready (Decade.rewind (ground p (11*(k+1))) (drive (p k)) j (11-j))
        (layer (memory p k) (p k) j) (run (run x (11*k)) j) := by
    induction j with
    | zero =>
      have f (m b : Bool) : layer m b 0=state m := by cases m <;> cases b <;> rfl
      rw [f]
      exact g
    | succ j ih =>
      have w := ih (by omega)
      rw [show 11-j=11-(j+1)+1 by omega,Decade.rewind] at w
      exact w.tick (Stop.checked _ _ ⟨_,e⟩)
        ((show ∀ m b : Bool, ∀ u : Fin 11,
          (layer m b (u.val+1)).width≤35 by decide +kernel) _ _ ⟨j,e⟩)
  rw [run_add]
  exact (v t l).2

theorem read (h : Installed p x) (q : memory p k=false) (d : Nat) (l : d<11) :
    run x (11*k+d) 5=(if p k then (0x426:Nat) else 0x726).testBit d := by
  have b := layerAt h k d (by omega)
  rw [q,run_add] at b
  obtain ⟨i,f⟩ := b
  have l' : 5≤(layer false (p k) d).width := (fifth _ ⟨_,l⟩).1
  rw [run_add,show (5:Int)=1+↑(4:Nat) by decide,
    ←low_bit (run (run x (11*k)) d) (i:=4) (by decide),
    Agree.truncate _ (layer false (p k) d).width _ (by omega),f]
  exact (fifth _ ⟨_,l⟩).2 i

theorem quiet (h : Installed p x) (a : ∀ j,j≤t/11 → p j=false) :
    run x t 5=idle t := by
  have m : memory p (t/11)=false := by
    apply Bool.eq_false_iff.mpr
    intro y
    obtain ⟨j,u,v⟩ := (stored _ _).mp y
    exact Bool.false_ne_true ((a _ (by omega)).symm.trans v)
  have v := read h m (t%11) (by omega)
  rw [a _ (by omega),show 11*(t/11)+t%11=t by omega] at v
  exact v

theorem through (h : Installed p x) (f : First p k) (l : t<11*k+8) :
    run x t 5=idle t := by
  by_cases e : t<11*k
  · exact quiet h fun j a => f.2 _ (by omega)
  have v := read h (f.empty (j:=k) (by omega)) (t%11) (by omega)
  rw [f.1,show 11*k+t%11=t by omega] at v
  have y : ∀ i : Fin 8,(0x426:Nat).testBit i.val=(0x726:Nat).testBit i.val := by
    decide +kernel
  exact v.trans (y ⟨_,by omega⟩)

theorem miss (h : Installed p x) (f : First p k) :
    idle (11*k+8)=true ∧ run x (11*k+8) 5=false := by
  constructor
  · unfold idle
    rw [show (11*k+8)%11=8 by omega]
    decide
  rw [read h (f.empty (by omega)) _ (by decide),f.1]
  decide

theorem detect (h : Installed p x) (f : First p k) (e : 0<k) :
    loss x (11*k+8) ∧ ∀ t<11*k+8,11≤t → run x t 5=run x (t-11) 5 := by
  refine ⟨⟨by omega,?_,(miss h f).2⟩,?_⟩
  · rw [through h f (by omega),←period,Nat.sub_add_cancel (by omega)]
    exact (miss h f).1
  intro t l u
  rw [through h f l,through h f (by omega),←period (t-11),Nat.sub_add_cancel u]

theorem word (h : Installed p x) (f : First p k) :
    mark x (11*k+8) ∧ ∀ t<11*k+8,¬mark x t := by
  constructor
  · refine ⟨by omega,?_,?_,(miss h f).2⟩
    all_goals rw [through h f (by omega)]
    · unfold idle
      rw [show (11*k+8-2)%11=6 by omega]
      decide
    · unfold idle
      rw [show (11*k+8-1)%11=7 by omega]
      decide
  rintro t u ⟨e,a,b,c⟩
  apply absent (t-2)
  rw [show t-2+1=t-1 by omega,show t-2+2=t by omega]
  exact ⟨(through h f (by omega)).symm.trans a,(through h f (by omega)).symm.trans b,
    (through h f u).symm.trans c⟩

end Rule30.Quick.Stop.Fifth
