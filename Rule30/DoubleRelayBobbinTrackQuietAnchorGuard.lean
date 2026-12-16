import Rule30.DoubleRelayBobbinTrackQuietAnchorEdit
import Rule30.DoubleRelayBobbinTrackQuietTrioCalibrate

/-! Each of seven different ranks can read an X opening directly.
Higher ranks inspect bits of the same byte, so further letters do
not enter the test. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Guard
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false

abbrev Index := Fin 7
def rank (i : Index) := 7-i.val
def tone (k : Nat) (i : Index) := Trio.profile k 0 (rank i)
def accepts (k : Nat) (i : Index) (t : Nat) :=
  decide (tone k i t=true ∧ tone k i (t+1)=false ∧ tone k i (t+2)=false)

def phase (k : Nat) (i : Index) :=
  ((List.range 384).find? (accepts k i)).getD 0

theorem range (i : Index) : 1≤rank i ∧ rank i≤7 := by unfold rank;omega

theorem calibrated (k : Nat) (i : Index) :
    phase k i<384 ∧ tone k i (phase k i)=true ∧
      tone k i (phase k i+1)=false ∧ tone k i (phase k i+2)=false := by
  have x : ∀i : Index, ∃n,2^(rank i)=2*n ∧ n≤64 := by
    intro y
    have e := range y
    refine ⟨2^(rank y-1),?_,Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : rank y-1≤6)⟩
    rw [←Nat.pow_succ',show (rank y-1).succ=rank y by omega]
  obtain ⟨n,g,h⟩ := x i
  have v : Trio.Flip (fun j => !tone k i j) (2*n) := by
    intro j
    rw [←g]
    simp only [tone]
    rw [Trio.flip k 0 (rank i) j]
  obtain ⟨j,l,a⟩ := Trio.consecutive v
  have b : accepts k i j=true := by simpa [accepts] using a
  obtain ⟨m,q⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨j,List.mem_range.mpr (by omega),b⟩ :
      ((List.range 384).find? (accepts k i)).isSome=true)
  have p := List.find?_some q
  rw [accepts,decide_eq_true_eq] at p
  rw [phase,q]
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some q),p⟩

theorem ignores (k : Nat) (i : Index) (j m : Nat) :
    tone k i (j+256*m) = tone k i j :=
  Trio.periodic (Nat.dvd_mul_right_of_dvd
    (Nat.pow_dvd_pow 2 (by have := range i;omega : rank i+1≤8)) m)

theorem letter (k : Nat) (i : Index) (u : Word) :
    tone k i (phase k i+number (Weave.input u))=decide (u=[]) := by
  obtain ⟨_,a,b,c⟩ := calibrated k i
  cases u with
  | nil => exact a
  | cons y w =>
    rw [head_byte,←Nat.add_assoc,ignores]
    cases y
    · exact b
    exact c

def stamp (k : Nat) (s : Hands) (r : Nat) (i : Index) :=
  s.elapsed+2^k*(1021+1024*i.val+2*phase k i+8192*r)

def source (k : Nat) (i : Index) := k+rank i

def sample (x : Row) (k : Nat) (s : Hands) (r : Nat) (i : Index) :=
  ray x (source k i) (stamp k s r i)

theorem precise {w u : Word} {s : Hands} {k : Nat} (h : synced w (Weave.input u) k s)
    (r : Nat) (i : Index) :
    sample (board w) k s r i=decide (u=[]) := by
  have e : age 0 w+stamp k s r i=
      2^(k+1)*(phase k i+number (Weave.input u)+256*(2+2*i.val+16*r)) := by
    rw [stamp,←Nat.add_assoc,h.1,age,Nat.pow_succ,←Nat.mul_add,Nat.mul_assoc]
    congr 1
    omega
  rw [←letter k i u,←ignores k i _ (2+2*i.val+16*r),tone,Trio.profile,
    Nat.add_zero,←e,clock.add,show clock.P=1 by rfl,Nat.one_mul,
    show k+1+rank i=source k i+1 by unfold source;omega]
  rfl

theorem high (c : Weave.Table) (w : Word) (j r : Nat) (i : Index) :
    let p := Weave.program c
    let a := Weave.input w
    let x := board a
    let k := visit p a.length x j
    sample x k (hands p a.length x k) r i = pulse p a.length x j r := by
  have h := aligned (Weave.program c) (Weave.input w)
    (arrival (Weave.program c) (Weave.input w) (2*j))
  rw [at_round] at h
  exact (precise h r i).trans (exact_x c w j r).symm

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Guard
