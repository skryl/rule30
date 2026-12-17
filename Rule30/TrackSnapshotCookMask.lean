import Rule30.TrackSnapshotCookWord
import Rule30.WatchedEncoding

/-! A kernel-checked search using a list of proposed locations per tick.
Each set bit of the result certifies an actual word. No assumption about
the proposed locations, their uniqueness, or their coverage is needed. -/
namespace Rule30.TrackSnapshotCook.Mask
open Cook (Axis Marker)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
set_option Elab.async false

/-- As in rays, but with 14 empty bits between successive sites. -/
def spaced : Nat → Nat
  | 0 => 2^(830*15)
  | n+1 =>
    let x := spaced n
    x ^^^ ((x >>> 15) ||| (x >>> 30))

/-- Shift future slices by 15 for the right-moving frame and 1 for
the time offset. A field holds readings from a stationary cell. -/
def stack (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => spaced t ||| ((stack (t+1) n) <<< 16)

def view (a : Axis) (t : Nat) := match a with
  | .space => rays 830 t
  | .time => stack t 15

def width (a : Axis) := match a with
  | .space => 14
  | .time => 15

def stride (a : Axis) := match a with
  | .space => 1
  | .time => 15

/-- A low byte gives the number of sites, followed by ten bits per
offset. Starting at ray 30 keeps all fifteen time samples available. -/
def select (r n : Nat) := 30+((r >>> (8+10*n))%1024)

def code (a : Axis) (t j : Nat) := ((view a t) >>> (stride a*j)) % (2^width a)

def horizontal (a : Axis) (t r : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => horizontal a t r n ||| (1 <<< (code a t (select r n)))

def sweep (a : Axis) (t : Nat) : List Nat → Nat
  | [] => 0
  | r::rs => horizontal a t r (r%256) ||| sweep a (t+1) rs

set_option exponentiation.threshold 12500 in
/-- Only multiples of 15 can be occupied in the spaced orbit. -/
theorem spread (t i k : Nat) (l : k<15) :
    (spaced t).testBit (15*i+k) = ((decide (k=0)) && (rays 830 t).testBit i) := by
  induction t generalizing i with
  | zero =>
    rw [spaced,rays,Nat.testBit_two_pow,Nat.testBit_two_pow]
    by_cases h : k=0
    · simp only [decide_eq_true h,Bool.true_and]
      exact decide_eq_decide.mpr (by omega)
    rw [decide_eq_false h,Bool.false_and,decide_eq_false (by omega)]
  | succ t ih =>
    simp only [spaced,rays,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight]
    rw [show 15+(15*i+k)=15*(1+i)+k by omega,
      show 30+(15*i+k)=15*(2+i)+k by omega,ih,ih,ih]
    cases decide (k=0) <;> simp

theorem field (t n i k : Nat) (a : n≤15) (b : 2*n≤i) (l : k<15) :
    (stack t n).testBit (15*i+k) =
      (decide (k<n) && run single (t+k) (-830+↑t+↑i)) := by
  induction n generalizing t i k with
  | zero => simp [stack]
  | succ n ih =>
    rw [stack,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true (by omega),
      Bool.true_and,spread _ _ _ l,ray]
    cases k with
    | zero =>
      rw [show 15*i+0-16=15*(i-2)+14 by omega,ih _ _ _ (by omega) (by omega) (by omega)]
      simp [show ¬14<n by omega]
    | succ k =>
      rw [show 15*i+(k+1)-16=15*(i-1)+k by omega,ih _ _ _ (by omega) (by omega) (by omega),
        show t+1+k=t+(k+1) by omega,
        show -(830:Int)+↑(t+1:Nat)+↑(i-1:Nat)= -830+↑t+↑i by omega]
      simp

theorem sample (m : Marker) (t j : Nat) (k : Fin m.word.length)
    (h : m.word.length≤width m.axis) (l : 30≤j) :
    (code m.axis t j).testBit k.val =
      run single (t+m.dt k) (-830+↑t+↑j+↑(m.dx k)) := by
  rw [code,Nat.testBit_mod_two_pow,decide_eq_true (Nat.lt_of_lt_of_le k.isLt h),
    Bool.true_and,Nat.testBit_shiftRight]
  cases m with
  | mk a w e =>
    cases a with
    | space =>
      change (rays 830 t).testBit (1*j+k.val) = run single t (-830+↑t+↑j+↑k.val)
      rw [ray,show -(↑(830:Nat):Int)+↑t+↑(1*j+k.val:Nat)= -830+↑t+↑j+↑k.val by omega]
    | time =>
      have b : k.val<15 := Nat.lt_of_lt_of_le k.isLt h
      change (stack t 15).testBit (15*j+k.val)=run single (t+k.val) (-830+↑t+↑j+↑(0:Nat))
      rw [field _ _ _ _ (Nat.le_refl _) l b,decide_eq_true b,Bool.true_and,
        Int.ofNat_zero,Int.add_zero]

theorem location (a : Axis) (t r n v : Nat) (h : (horizontal a t r n).testBit v=true) :
    ∃j,30≤j ∧ j<1054 ∧ code a t j=v := by
  induction n with
  | zero => simp [horizontal] at h
  | succ n ih =>
    rw [horizontal,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,
      decide_eq_true_eq] at h
    rcases h with b | b
    · exact ih b
    exact ⟨select r n,by unfold select;omega,by unfold select;omega,by omega⟩

theorem extract (a : Axis) (t : Nat) (rs : List Nat) (v : Nat)
    (h : (sweep a t rs).testBit v=true) :
    ∃u j,u<t+rs.length ∧ 30≤j ∧ j<1054 ∧ code a u j=v := by
  induction rs generalizing t with
  | nil => simp [sweep] at h
  | cons r rs ih =>
    rw [sweep,Nat.testBit_or,Bool.or_eq_true] at h
    rw [List.length_cons]
    rcases h with b | b
    · obtain ⟨j,c,d,e⟩ := location _ _ _ _ _ b
      exact ⟨t,j,by omega,c,d,e⟩
    obtain ⟨u,j,c,d,e,f⟩ := ih _ b
    exact ⟨u,j,by omega,d,e,f⟩

def full (a : Axis) := 2^(2^width a)-1

theorem complete (m : Marker) (h : m.word.length≤width m.axis) (rs : List Nat)
    (a : sweep m.axis 0 rs=full m.axis) :
    ∃ (t : Nat) (i : Int),t<rs.length ∧ (-800:Int)+↑t≤i ∧ i<(224:Int)+↑t ∧
      m.present single t i := by
  let v := Watched.pack m.word % 2^width m.axis
  have b : (sweep m.axis 0 rs).testBit v=true := by
    rw [a,full,Nat.testBit_two_pow_sub_one,decide_eq_true (Nat.mod_lt _ (Nat.two_pow_pos _))]
  obtain ⟨t,j,c,d,e,f⟩ := extract _ _ _ _ b
  refine ⟨t,-830+↑t+↑j,by omega,by omega,by omega,?_⟩
  intro k
  change run single (t+m.dt k) (-830+↑t+↑j+↑(m.dx k)) = m.word.get k
  rw [←sample m t j k h d,f]
  unfold v
  rw [Nat.testBit_mod_two_pow,decide_eq_true (Nat.lt_of_lt_of_le k.isLt h),
    Bool.true_and,Watched.pack_bit,List.getElem?_eq_getElem k.isLt]
  rfl

end Rule30.TrackSnapshotCook.Mask
