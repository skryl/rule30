import Rule30.PentaTollEastStrikeGridFifoCadencePadding

/-! On arbitrary finite tables, changing the initial program counter
shifts the interpreter numeral by three places per label. The shift
flips padding parity at will, while preserving the entire initial
plain-cell interval. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Entry
open DoubleRelay.Bobbin
open Weave.Counter (level)
open Weave.Index (reverse)
open TrackLyric.Half (plain stem)
open scoped List
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 1500

theorem shift {z : Nat} (nz : z≠0) (k : Nat) :
    (z*2^k).log2=z.log2+k := by
  have pos : z*2^k≠0 := Nat.ne_of_gt (Nat.mul_pos (by omega) (Nat.two_pow_pos _))
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.log2_lt pos,Nat.succ_eq_add_one,show z.log2+k+1=z.log2+1+k by omega,Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos _)
  rw [Nat.le_log2 pos,Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.log2_self_le nz)

theorem remove (z k j : Nat) : reverse (k+j) (z*2^j)=reverse k z := by
  induction j with
  | zero => rw [Nat.pow_zero,Nat.mul_one,Nat.add_zero]
  | succ j ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.add_succ,reverse,
      Nat.mul_div_cancel _ (by decide),Nat.mul_mod_left,Nat.mul_zero,Nat.add_zero,ih]

theorem oddPower (z : Nat) (h : z%2=1) (k : Nat) : z^k%2=1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ,Nat.mul_mod,ih,h]

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def data := 7^Universal.data p*11^s.x*13^s.y
def rank := (data p s).log2

theorem odd : data p s%2=1 := by
  rw [data,Nat.mul_mod,Nat.mul_mod (7^_) (11^_),oddPower 7 (by decide),
    oddPower 11 (by decide),oddPower 13 (by decide)]

theorem number : (Universal.initial p s).x=data p s*2^(3*s.pc.val) := by
  simp only [Universal.initial,Universal.number,Universal.pack,data,Nat.pow_zero,Nat.mul_one]

theorem height : level (Universal.initial p s)=rank p s+3*s.pc.val := by
  rw [level,number,show (Universal.initial p s).y=0 from rfl,Nat.max_zero]
  exact shift (by have := odd p s;omega) _

theorem marker :
    2^rank p s≤Weave.Counter.address (level (Universal.initial p s)) (Universal.initial p s).x := by
  rw [Weave.Counter.address,height,number,
    show rank p s+3*s.pc.val+1=rank p s+1+3*s.pc.val by omega,remove,
    reverse,odd,Nat.mul_one]
  exact Nat.le_add_left _ _

theorem cell (i : Nat) (l : i<2^rank p s) :
    Weave.Counter.origin (Universal.initial p s) (level (Universal.initial p s)) i=plain i := by
  have b : i<2^level (Universal.initial p s) := Nat.lt_of_lt_of_le l
    (Nat.pow_le_pow_right (by decide) (by rw [height];omega))
  have g := Nat.ne_of_lt (Nat.lt_of_lt_of_le l (marker p s))
  rw [Weave.Counter.origin,show (Universal.initial p s).y=0 from rfl,
    show (Universal.initial p s).pc=Universal.entry from rfl,Weave.Counter.label,Weave.Counter.label,
    decide_eq_false g,Weave.Counter.address,Weave.Index.nil,decide_eq_false (Nat.ne_of_lt b)]
  rfl

theorem shared (m : Nat) (a : 0<m) (l : m≤2^rank p s) :
    stem m <+: Track.Latch.Fixed.word p s := by
  have h : m≤2^level (Universal.initial p s) :=
    Nat.le_trans l (Nat.pow_le_pow_right (by decide) (by rw [height];omega))
  have pre : Weave.Index.array m plain <+: Weave.Counter.compact (Universal.initial p s) :=
    TrackLyric.Half.arrayPrefix (by rw [Weave.Counter.width,Nat.pow_succ];omega)
      (fun j b => (cell p s j (by omega)).symm)
  obtain ⟨v,e⟩ := pre
  rw [Track.Latch.Fixed.word,Track.Latch.Fixed.cells,Weave.Counter.Small.input,←e,List.map_append,
    TrackLyric.Half.front_join _ _ _ _ (by rw [List.length_map,Weave.Index.array_length];omega)]
  exact List.prefix_append _ _

theorem large : s.x≤rank p s := by
  unfold rank
  apply (Nat.le_log2 (show data p s≠0 by have := odd p s;omega)).mpr
  rw [data]
  exact Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤11) _) (Nat.le_trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) (Nat.le_mul_of_pos_right _
      (Nat.pow_pos (by decide))))

theorem parity :
    Startup.pad p s=if (rank p s+3*s.pc.val)%2=0 then 2 else 6 := by
  rw [Startup.parity,height]

/-- Either padding length can be obtained on each two-label program
without changing any of the first 2^x array cells. -/
theorem realize (q : Fin 2 → Two.Instr (Fin 2)) (x d : Nat) (h : d=2 ∨ d=6) :
    ∃u : Two.Config (Fin 2), Startup.pad q u=d ∧ x≤rank q u := by
  let u : Two.Config (Fin 2) := ⟨0,x,0⟩
  let v : Two.Config (Fin 2) := ⟨1,x,0⟩
  by_cases e : Startup.pad q u=d
  · exact ⟨u,e,large q u⟩
  refine ⟨v,?_,large q v⟩
  rw [parity,show u.pc.val=0 from rfl] at e
  rw [parity,show v.pc.val=1 from rfl,show rank q v=rank q u from rfl]
  split at e <;> split <;> omega

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Entry
