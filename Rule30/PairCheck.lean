import Rule30.FrontPass

/-!
A certificate for an arbitrary finite leading strip. Its continuation
can be any member of a finite family, followed by an unrestricted tail.
A successful check also verifies two boundary columns up to the
specified time. The family may discard unused high bits in one step.
-/
namespace Rule30.Rotor.Front.Pair
open Ruler

structure Family where
  width : Nat
  count : Nat
  data : Nat
  deriving DecidableEq

def Family.word (s : Family) (i : Nat) := (s.data >>> (s.width*i)) &&& mask s.width

def Family.extend (s : Family) (i : Nat) :=
  s.word (i%s.count) ||| ((i/s.count) <<< s.width)

def Member (s : Family) (y : Row) (j : Int) :=
  ∃ i<s.count, Fits y j s.width (s.word i)

def Mark (s : Family) (k w : Nat) (y : Row) (j : Int) :=
  Fits y j k w ∧ Member s y (j+k)

def Columns (v n : Nat) (y : Row) (j : Int) :=
  ∀ i<n, Fits (frame y i) j 2 (v >>> (2*i))

structure Trial where
  extra : Nat
  gain : Nat
  pins : Nat
  fixed : Nat
  map : Nat
  dst : Family

def Trial.next (a : Trial) (i : Nat) := (a.map >>> (10*i)) &&& 1023

def image (s : Family) (a : Trial) (i : Nat) :=
  E (a.pins ||| (s.extend i <<< 2)) &&& mask (a.dst.width+a.gain)

def pass (s : Family) (a : Trial) : Nat → Bool
  | 0 => true
  | n+1 =>
    let h := Nat.land (Nat.shiftRight a.map (Nat.mul 10 n)) 1023
    let z := Nat.land (Nat.shiftRight s.data (Nat.mul s.width (Nat.mod n s.count))) (mask s.width)
    let d := Nat.lor z (Nat.shiftLeft (Nat.div n s.count) s.width)
    let u := Nat.lor a.pins (Nat.shiftLeft d 2)
    let x := Nat.land (Nat.xor u (Nat.lor (Nat.shiftRight u 1) (Nat.shiftRight u 2)))
      (mask (Nat.add a.dst.width a.gain))
    let r := Nat.land (Nat.shiftRight a.dst.data (Nat.mul a.dst.width h)) (mask a.dst.width)
    Nat.ble (Nat.succ h) a.dst.count &&
      Nat.beq x (Nat.lor a.fixed (Nat.shiftLeft r a.gain)) &&
      pass s a n

theorem pass.sound {s : Family} {a : Trial} {n : Nat} (h : pass s a n=true) :
    ∀ i<n, a.next i<a.dst.count ∧
      image s a i=(a.fixed ||| (a.dst.word (a.next i) <<< a.gain)) := by
  induction n with
  | zero => intro i hi;omega
  | succ n ih =>
    simp only [pass,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
    intro i hi
    by_cases e : i=n
    · rw [e];exact h.1
    exact ih h.2 i (by omega)

def Valid (s : Family) (a : Trial) (k w v : Nat) : Prop :=
  2≤k ∧ a.dst.width+a.gain≤s.width+a.extra ∧
  (w &&& 3)=(v &&& 3) ∧
  a.pins=((w >>> (k-2)) &&& 3) ∧
  a.fixed=(((E w) >>> (k-2)) &&& mask a.gain) ∧
  a.fixed<2^a.gain ∧ a.pins<4 ∧
  pass s a (s.count*2^a.extra)=true

instance (s : Family) (a : Trial) (k w v : Nat) : Decidable (Valid s a k w v) := by
  unfold Valid;infer_instance

variable {s t u : Family} {a : Trial} {j : Int} {w v k l r n m i : Nat} {y : Row}

theorem Member.extend (h : Member s y j) (n : Nat) :
    ∃ i : Fin (s.count*2^n), Fits y j (s.width+n) (s.extend i) := by
  have d : Guard ⟨0,1,0⟩ y (j+s.width) :=
    ⟨0,by decide,fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  obtain ⟨v,vh⟩ := d.extend n
  obtain ⟨i,l,e⟩ := h
  have low : v.val<2^n := by simpa using v.isLt
  have lt : i+s.count*v.val<s.count*2^n := by
    have z := Nat.mul_le_mul_left s.count low
    rw [Nat.mul_succ] at z;omega
  refine ⟨⟨_,lt⟩,?_⟩
  dsimp only [Family.extend]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt l,Nat.zero_add]
  simp [Class.extend,Class.word,mask] at vh
  apply e.join vh
  rw [Family.word,mask,Nat.shiftLeft_eq,Nat.one_mul]
  have q : (s.data >>> (s.width*i)) &&& (2^s.width-1)≤2^s.width-1 := Nat.and_le_right
  have z : 0<2^s.width := Nat.pow_pos (by decide)
  omega

theorem Valid.step (h : Valid s a k w v) (g : Mark s k w y j) :
    Mark a.dst (k-2+a.gain) (E w) (frame y 1) j ∧ Fits y j 2 v := by
  obtain ⟨bound,le,eq,pins,fixed,small,ps,routes⟩ := h
  obtain ⟨known,mem⟩ := g
  have read (z : Nat) (low : z<2) : (3:Nat).testBit z=true := by
    rw [show 3=Rule30.Plan.Packed.ones 2 by rfl,Rule30.Plan.Packed.ones_bit,decide_eq_true low]
  have tail : Fits y (j+↑k-2) 2 a.pins := by
    intro i hi
    rw [pins,Nat.testBit_and,Nat.testBit_shiftRight,read _ hi,Bool.and_true,
        show j+↑k-2+↑i=j+↑(k-2+i:Nat) by omega,known _ (by omega)]
  obtain ⟨index,input⟩ := mem.extend a.extra
  have add : Fits y (j+↑k-2+↑(2:Nat)) (a.dst.width+a.gain) (s.extend index) := by
    rw [show j+↑k-2+↑(2:Nat)=j+k by omega]
    exact fun _ hi => input _ (by omega)
  have out : Fits (frame y 1) (j+↑k-2) (a.dst.width+a.gain) (image s a index) :=
    (tail.join add ps).next
  obtain ⟨li,next⟩ := pass.sound routes index index.isLt
  rw [next,Nat.add_comm] at out
  obtain ⟨suffix,final⟩ := out.split small
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro z hz
    by_cases lo : z<k-2
    · rw [tick,E_bit,show j+↑z+1=j+↑(z+1:Nat) by omega,
        show j+↑z+2=j+↑(z+2:Nat) by omega,known _ (by omega),known _ (by omega),known _ (by omega)]
    have use := suffix (z-(k-2)) (by omega)
    rw [show j+↑k-2+↑(z-(k-2):Nat)=j+z by omega,fixed,Nat.testBit_and,
        Nat.testBit_shiftRight,show mask a.gain=Rule30.Plan.Packed.ones a.gain by rfl,
        Rule30.Plan.Packed.ones_bit,decide_eq_true (by omega),Bool.and_true,
        show k-2+(z-(k-2))=z by omega] at use
    exact use
  · rw [show j+↑(k-2+a.gain:Nat)=j+k-2+a.gain by omega]
    exact ⟨_,li,final⟩
  intro z hz
  have e := congrArg (fun u : Nat => u.testBit z) eq
  dsimp only at e
  rw [Nat.testBit_and,Nat.testBit_and,read _ hz,Bool.and_true,Bool.and_true] at e
  exact (known _ (by omega)).trans e

def verify (t : Family) (l : Nat) (s : Family) (k w v : Nat) : List Trial → Bool
  | [] => decide (s=t ∧ k=l)
  | a::rest =>
    decide (Valid s a k w v) &&
    verify t l a.dst (k-2+a.gain) (E w) (v >>> 2) rest

def Route (s t : Family) (k l w v n : Nat) : Prop :=
  ∀ (y : Row) (j : Int), Mark s k w y j →
    Mark t l (evolve w n) (frame y n) j ∧ Columns v n y j

theorem verified (ps : List Trial) (h : verify t l s k w v ps=true) :
    Route s t k l w v ps.length := by
  induction ps generalizing s k w v with
  | nil =>
    simp only [verify,decide_eq_true_eq] at h
    intro y j e
    rw [List.length_nil,origin,evolve,← h.1,← h.2]
    exact ⟨e,fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | cons p ps ih =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at h
    intro y j e
    obtain ⟨a,b⟩ := h.1.step e
    obtain ⟨fin,rest⟩ := ih h.2 _ _ a
    rw [List.length_cons]
    constructor
    · rw [evolve,Nat.add_comm,add];exact fin
    intro i hi
    cases i with
    | zero => rw [origin,Nat.mul_zero,Nat.shiftRight_zero];exact b
    | succ i =>
      have z := rest i (by omega)
      rw [← add,← Nat.shiftRight_add] at z
      rw [show 2*(i+1)=2+2*i by omega,Nat.add_comm i 1]
      exact z

theorem Route.combine (a : Route s t k l (evolve w i) (v >>> (2*i)) n)
    (b : Route t u l r (evolve w (i+n)) (v >>> (2*(i+n))) m) :
    Route s u k r (evolve w i) (v >>> (2*i)) (n+m) := by
  intro y j e
  obtain ⟨a1,a2⟩ := a _ _ e
  rw [evolve_add] at b
  obtain ⟨b1,b2⟩ := b _ _ a1
  rw [add,evolve_add]
  refine ⟨b1,?_⟩
  intro z hz
  by_cases lt : z<n
  · exact a2 _ lt
  have d := b2 (z-n) (by omega)
  rw [← add,show n+(z-n)=z by omega,← Nat.shiftRight_add,
      show 2*(i+n)+2*(z-n)=2*i+2*z by omega] at d
  rw [← Nat.shiftRight_add]
  exact d

end Rule30.Rotor.Front.Pair
