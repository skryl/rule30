import Rule30.CompassTallyDepth

/-!
Read both operands of each deeper countdown from one row. Every
finite pair occurs at arbitrarily late times and arbitrarily great
depths of the same initial orbit. The choice of which level to
observe is external.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Tally
open Odometer (Clock)
open Ruler (frame add)
open HeadContact (Train)
open Pulse (Word Path)

namespace Board
variable (q : Board)

def readC (j a : Nat) (x : Row) (w : Nat) :=
  invert (j+w) (q.e.clock.decode ((q.deeper j).dial a) (q.e.memory x)
    (q.i+(j+w))/2^q.i)/2^j

theorem readLevel (j a c w : Nat) : q.readC j a (q.level j a c) w=c%2^w := by
  have f : q.e.clock.decode ((q.deeper j).dial a) (q.e.memory (q.level j a c))
      (q.i+(j+w))=(2^q.i*rank (point j c))%2^(q.i+(j+w)) := by
    apply q.e.clock.read ((q.deeper j).lawful a)
    intro m hm
    rw [Clock.sample,dial,q.e.state]
    change _=q.e.memory (frame (q.e.attach (q.e.memory _)) _) _
    rw [q.e.restore]
    rfl
  rw [readC,f,Nat.pow_add 2 q.i,Nat.mod_mul_right_div_self,
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),inverted,
    Nat.pow_add,Nat.mod_mul_right_div_self,quotient]

theorem path {j a : Nat} (h : a≤(q.deeper j).cap) (c : Nat) :
    Path (q.level j a c) (q.tap j) ((q.deeper j).pulse a) true := by
  have f := (q.deeper j).marker h c
  have u : q.tap j<(q.deeper j).pulse a := f.order
  exact ⟨u,(q.agrees _ _ _ _ (by omega)).trans f.first,
    (q.agrees _ _ _ _ (by omega)).trans f.second,
    fun i l hi => (q.agrees _ _ _ _ (by omega)).trans (f.gap i l hi)⟩

theorem levelA {j a : Nat} (h : a≤(q.deeper j).cap) (c : Nat) :
    (q.deeper j).readA (q.level j a c)=a := by
  have g : (fun i : Nat => q.level j a c ((q.deeper j).r+↑i+1)) =
      (fun i : Nat => (q.deeper j).row a c ((q.deeper j).r+↑i+1)) := by
    funext i
    apply q.agrees
    rw [show (q.deeper j).r=q.tap j from rfl]
    omega
  rw [readA,g]
  exact (q.deeper j).measured h _

theorem levelRead {j a : Nat} (h : a≤(q.deeper j).cap) (c w : Nat) :
    let x := q.level j a c
    let y := frame x (q.levelCost j a c)
    let read := (q.deeper j).readA
    read x=a ∧ q.readC j (read x) x w=c%2^w ∧
      read y=(q.deeper j).nextA a ∧
      q.readC j (read y) y w=(c+(x (q.tap j+2)).toNat)%2^w := by
  dsimp only
  rw [q.levelA h,q.readLevel,q.levelStep h,q.levelA ((q.deeper j).bound h),q.readLevel,
    (q.signal h _).1,(bump ..).1]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem progress (b n : Nat) : n≤q.laps b n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h := q.positive 0 (b+n)
    rw [cost,if_pos rfl] at h
    rw [laps]
    omega

theorem reached {a : Nat} (h : a≤q.cap) (b m : Nat) (u : b<m) :
    ∃ t, m-b≤t ∧ frame (q.row a b) t=q.row q.cap m := by
  let n := m-(b+1)
  have p := q.positive 0 b
  have v := q.progress (b+1) n
  refine ⟨a+(q.cost 0 b+q.laps (b+1) n),by unfold n at *;omega,?_⟩
  rw [add,q.count h b (Nat.le_refl _),Nat.sub_self,add,q.reset,q.again,
    show b+1+n=m by unfold n;omega]

/-- Fixed depth j is enough for all pairs whose first operand fits
that depth and whose entry index has not already passed. -/
theorem seen {a : Nat} (h : a≤q.cap) (b : Nat) {j d : Nat} (u : d≤(q.deeper j).cap)
    (c : Nat) (p : b<point j c) :
    ∃ t, point j c-b≤t ∧ frame (q.row a b) t=q.level j d c := by
  obtain ⟨t,m,e⟩ := q.reached h b _ p
  refine ⟨t+((q.deeper j).cap-d),by omega,?_⟩
  rw [add,e,q.alignment u]

/-- One fixed row, no bound on either operand. The sampled A and C
can be specified independently. -/
theorem allPairs {a : Nat} (h : a≤q.cap) (b d c bound : Nat) :
    ∃ j t, bound<j ∧ bound<t ∧ d≤(q.deeper j).cap ∧
      frame (q.row a b) t=q.level j d c := by
  let j := 2*d+b+bound+5
  have r := (q.height j).2
  have p : j<2^j := Nat.lt_two_pow_self
  have f : 2^j≤point j c+1 := by rw [indexed];exact Nat.le_mul_of_pos_right _ (by omega)
  have o : bound<j ∧ d≤(q.deeper j).cap ∧ bound+b<point j c := by unfold j at *;omega
  obtain ⟨t,u,v⟩ := q.seen h b o.2.1 c (by omega)
  exact ⟨j,t,o.1,by omega,o.2.1,v⟩

end Board

theorem retainedAtDepth (n j a c : Nat) (data : Word) :
    let q := board n data
    stored data.length ((q.deeper j).age a) (q.level j a c)=data := by
  let q := board n data
  have eq : (q.deeper j).e.period=period data.length := rfl
  let s := (q.deeper j).age a
  have le : s≤period data.length*(s+1) :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (eq ▸ (q.deeper j).e.active))
  have v : frame (q.level j a c) (roll data.length s)=
      q.e.phase (2^q.i*rank (point j c)+(s+1)) := by
    rw [Board.level,←add,roll,show (q.deeper j).age a=s from rfl,Nat.add_sub_of_le le,
      Train.phase_add,show q.e.period=period data.length from rfl]
    rfl
  change stored data.length s (q.level j a c)=data
  apply List.ext_getElem
  · simp [stored]
  intro i hi hj
  simp only [stored,List.getElem_ofFn,v]
  rw [q.e.reset _ _ (by change (0:Int)≤↑i+1;omega)]
  change HeadSplit.header data.length (Watched.pack data) (↑i+1)=_
  rw [HeadSplit.header,if_neg (by omega),if_pos (by omega),
    show (↑i+1-(1:Int)).toNat=i by omega,Watched.pack_bit,List.getElem?_eq_getElem hj]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Tally
