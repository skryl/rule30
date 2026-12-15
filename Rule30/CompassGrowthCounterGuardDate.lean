import Rule30.CompassGrowthCounterGuardPhase

/-!
The initial width bounds all dates and gate locations for a chosen
finite prefix. The bound does not inspect later program states.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Guard
open Fast.Delay (Regular power)
open Scale.Fresh (single Ready)

variable {k : Nat} (p : Program k) (c : State k)

def start := (initial p c).width/2
def origin := power (initial p c)-1
def slot (n : Nat) := origin p c+2*n
def height (n : Nat) := 4*(slot p c n+1)+4
def stamp (n : Nat) := elapsed (initial p c) n+1
def address (i : Nat) := power (state (initial p c) i)-1

theorem regular : Regular (program p) (save p c) (initial p c) := by
  have e : Fast.reference (program p) 0 (save p c)=initial p c := by
    rw [Fast.reference,show Fast.offset (limit k) 0 (total (save p c))=0 by
      unfold Fast.offset level
      rw [show (0:Nat).log2=0 by have := Nat.log2_le_self 0;omega]
      omega,Fast.origin,Ruler.origin]
    rfl
  rw [←e]
  exact Fast.Delay.regular _ _ _

theorem stage (i : Nat) :
    Regular (program p) (save p (source p c i)) (state (initial p c) i) := by
  have h := (regular p c).always i
  rw [same_source] at h
  rw [((installed p c).paths i).1]
  exact h

theorem growth (i : Nat) :
    address p c i<address p c (i+1) ∧ address p c (i+1)≤address p c i+2 := by
  have h := stage p c i
  have q := h.growth
  have l := h.result.2.1
  have e := ((installed p c).trajectory i).1.times.2
  rw [address,address,show state (initial p c) (i+1)=follow (state (initial p c) i) by
    rw [state,Stop.successor],e]
  omega

theorem range (i : Nat) : 4≤address p c i ∧ address p c i≤slot p c i := by
  induction i with
  | zero =>
    have h := (regular p c).result.2.1
    unfold level at h
    change 4≤power (initial p c)-1 ∧ power (initial p c)-1≤power (initial p c)-1+2*0
    omega
  | succ i ih =>
    have h := growth p c i
    unfold slot at *
    omega

theorem location (e : k%2=0) (n : Nat) : address p c n=slot p c n := by
  have b := (regular p c).constant (Delay.parity e) n
  have g := (regular p c).result.2.1
  rw [address,((installed p c).paths n).1,b,slot,origin]
  omega

theorem mass (i : Nat) : total (source p c i)≤total c+i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    have b (q : State k) : total (Two.step p q)≤total q+1 := by
      rw [Two.step]
      cases p q.pc <;> simp only [total] <;> first | omega | split <;> simp [total] <;> omega
    rw [source,Stop.successor]
    exact Nat.le_trans (b _) (Nat.add_le_add_right ih _)

theorem parity (i : Nat) (a : 2*(total c+i)+4≤size k) :
    address p c i%2=size k%2 := by
  let q := save p (source p c i)
  obtain ⟨w,e⟩ := (stage p c i).canonical
  have f : (state (initial p c) i).width=(Fast.reference (program p) w q).bound :=
    e.trans (Fast.measured_at _ _ _).2.symm
  have z : total q=total (source p c i) := rfl
  have y := mass p c i
  rw [address,power,f,(Fast.index (program p) w q).1,Nat.add_sub_cancel,level,
    Delay.logarithm,z,Nat.max_eq_right (by omega)]
  omega

theorem located (n : Nat) (a : 2*(total c+n)+4≤size k) : address p c n=slot p c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := growth p c n
    have z := ih (by omega)
    have s := parity p c n (by omega)
    have t := parity p c (n+1) a
    unfold slot at *
    omega

theorem width (i : Nat) :
    (state (initial p c) i).width=(initial p c).width+2*elapsed (initial p c) i := by
  obtain ⟨a,f,_⟩ := (installed p c).trajectory i
  obtain ⟨_,b⟩ := a
  obtain ⟨_,g⟩ := installed p c
  have u := b.ready.edge
  rw [f] at u
  have v := (g.ready.after (elapsed (initial p c) i)).edge
  have e : -(↑(state (initial p c) i).width:Int)=
      -(↑(initial p c).width:Int)-2*↑(elapsed (initial p c) i) := by
    by_cases h : -(↑(state (initial p c) i).width:Int)<
        -(↑(initial p c).width:Int)-2*↑(elapsed (initial p c) i)
    · have q := v.2 _ h
      rw [u.1] at q
      contradiction
    by_cases l : -(↑(initial p c).width:Int)-2*↑(elapsed (initial p c) i)<
        -(↑(state (initial p c) i).width:Int)
    · have q := u.2 _ l
      rw [v.1] at q
      contradiction
    omega
  omega

theorem room {i n : Nat} (l : i≤n) :
    start p c+stamp p c i+depth (slot p c n)+1<2^(height p c n) := by
  let a := slot p c n
  have r : address p c i≤a := by
    have g := (range p c i).2
    unfold a slot at *
    omega
  have b : power (state (initial p c) i)≤a+1 := by unfold address at r;omega
  have f := (stage p c i).result.2.2.2
  rw [width] at f
  have d := bounds a
  have v := Nat.pow_le_pow_right (show 0<2 by decide) (show
    4*power (state (initial p c) i)+2≤4*(a+1)+2 by omega)
  have w := Nat.pow_le_pow_right (show 0<2 by decide) (show a+1≤4*(a+1)+2 by omega)
  rw [Nat.pow_succ 2 a] at w
  have j : 0<2^a := Nat.two_pow_pos _
  change (initial p c).width/2+(elapsed (initial p c) i+1)+depth a+1<2^(4*(a+1)+2+1+1)
  rw [Nat.pow_succ _ (4*(a+1)+2+1),Nat.pow_succ _ (4*(a+1)+2)]
  omega

theorem port_at (i : Nat) (d : branch (p (source p c i).pc)=true) :
    port (visit (input p c) i)= -↑(depth (address p c i)) := by
  let z := source p c i
  let u := state (initial p c) i
  have g : Live p z u := ((installed p c).trajectory i).1
  have y := Holds.recovered g (Table.signal (program p) u)
  rw [unchanged] at y
  have f : branch (program p (save p z).pc)=true := by
    rw [fetched]
    change branch (p z.pc)=true at d
    cases a : p z.pc <;> simp [branch,convert] at * <;> simp [a,branch] at d
  rw [visit,started,port,g.access,y.2.1]
  obtain ⟨_,j⟩ := g
  rw [j.port,if_pos f]
  change Fast.Delay.ray (limit k) u=_
  rw [(stage p c i).address]
  change (0:Int)-↑(depth (address p c i))=_
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Guard
