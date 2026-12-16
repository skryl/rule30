import Rule30.TrackQuorumDuetProbe
import Rule30.TrackPairReadSlots

/-! A padded binary label names a proposed unary size and deletion
word. The low bits of its strobe time normalize the target tap.
Reading the label uses only the absolute date. -/
namespace Rule30.TrackQuorum.Duet
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
open TrackPairRead.Serial (proposal returns markSize unpack decode)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

def unary : Word → Nat
  | false::w => unary w+1
  | _ => 0

def index (z : Word) := unary (proposal z)
def candidate (z : Word) := proposal (proposal z)

def pack (i : Nat) (h : Word) (k : Nat) :=
  List.replicate k false ++ true::(List.replicate i false ++ true::h)

theorem unpacked (i : Nat) (h : Word) (k : Nat) :
    index (pack i h k)=i ∧ candidate (pack i h k)=h ∧
      (pack i h k).length=k+i+h.length+2 := by
  have a : unary (List.replicate i false ++ true::h)=i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [List.replicate_succ,List.cons_append,unary,ih]
  simp only [index,candidate,pack,returns,a,List.length_append,List.length_cons,
    List.length_replicate,true_and]
  omega

def place (z : Word) := TrackPairRead.Serial.mark z*2^(4*z.length)
def name (s : Nat) :=
  let l := s.log2/5
  unpack l (s/2^(4*l))

theorem readName (z : Word) (d : Nat) (l : d<2^(4*z.length)) :
    name (place z+d)=z := by
  obtain ⟨a,b⟩ := markSize z
  have u : 2^(5*z.length)≤place z+d := by
    rw [show 5*z.length=z.length+4*z.length by omega,Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ a) (Nat.le_add_right _ _)
  have v : place z+d<2^(5*z.length+1) := by
    rw [show 5*z.length+1=z.length+1+4*z.length by omega,Nat.pow_add]
    have g := Nat.mul_le_mul_right (2^(4*z.length)) b
    rw [Nat.succ_mul] at g
    unfold place;omega
  have h := (Nat.le_log2 (by have := Nat.two_pow_pos (5*z.length);omega)).mpr u
  have m := (Nat.log2_lt (by omega)).mpr v
  rw [name,show (place z+d).log2/5=z.length by omega,place,Nat.mul_comm (TrackPairRead.Serial.mark z),Nat.mul_add_div
      (Nat.two_pow_pos _),Nat.div_eq_of_lt l,Nat.add_zero,decode]

variable {p : CTS.Program} (f : Family p)

def ready (z : Word) := f.rank (index z)+2≤4*z.length
instance (z : Word) : Decidable (ready f z) := by unfold ready;infer_instance
def strobe (z : Word) := place z + delay (f.tape (index z)) (f.rank (index z))
def due (z : Word) := (panel p).P*strobe f z

theorem code {z : Word} (l : ready f z) : name (strobe f z)=z :=
  readName _ _ (Nat.lt_of_lt_of_le (range _ _) (Nat.pow_le_pow_right (by decide) l))

theorem factor {z : Word} (l : ready f z) : 2^(f.rank (index z)+1) ∣ place z := by
  unfold ready at l
  exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _

theorem late (z : Word) : z.length<due f z := by
  have a : z.length<2^z.length := Nat.lt_two_pow_self
  have b := (markSize z).1
  have c := Nat.le_mul_of_pos_right (TrackPairRead.Serial.mark z) (Nat.two_pow_pos (4*z.length))
  have g := Nat.le_mul_of_pos_left (strobe f z) (show 0<(panel p).P from (panel p).e.positive _)
  unfold due strobe place at *
  omega

end Rule30.TrackQuorum.Duet
