import Rule30.TrackTripletSupply
import Rule30.TrackOriginClock

/-! Align the literal header to the 12-step multiplicative order of
two modulo 35. Only the header is padded. The queue starts with the
unmodified raw tape. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Align
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Spur
open Rotor.Front.Pair.Compass
open Queue (panel data launch)
open TrackOrigin (board)
open TrackTriplet (init moment samples)
open Latch (table)
open Ruler (frame)
set_option Elab.async false

variable {p : CTS.Program} {P u v w : Word} {H : Prop} {a b c i j k n : Nat}

def zeros (n : Nat) := 11-(n+1)%12
def pack (u : Word) := u++(true::List.replicate (zeros u.length) false)
def factor (u : Word) := 2^((pack u).length+1)

theorem width (u : Word) :
    (pack u).length= u.length+1+zeros u.length ∧ (pack u).length%12=11 ∧
    (pack u).length≤u.length+12 := by
  simp only [pack,zeros,List.length_append,List.length_cons,List.length_replicate]
  omega

theorem neutral (u : Word) : factor u%35=1 := by
  have e := width u
  exact TrackChime.twelve (by omega)

def erase (v : Word) := (((v.reverse.dropWhile (!·)).drop 1).reverse)

private theorem drop (u : Word) (k : Nat) :
    (List.replicate k false ++ (true::u)).dropWhile (!·)=true::u := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.cons_append];exact ih

theorem unpack (u : Word) : erase (pack u)=u := by
  simp only [erase,pack,List.reverse_append,List.reverse_cons,List.reverse_replicate,
    List.append_assoc,List.cons_append,List.nil_append,drop,List.drop_succ_cons,List.drop_zero,
    List.reverse_reverse]

def input (p : CTS.Program) (u : Word) := (TrackOrigin.literal p).row (pack u)

theorem compact (p : CTS.Program) (u : Word) :
    (TrackOrigin.literal p).data (pack u) =
      [true,false]++u++[true]++List.replicate (zeros u.length) false++data p++[true] := by
  rw [(TrackOrigin.compact _ _).2.2]
  simp [pack]

theorem separate {s t : Nat} {d : Int}
    (e : TrackOrigin.Match (run (input p u) s) (run (input p v) t) d) :
    u=v ∧ s=t ∧ d=0 := by
  obtain ⟨q,a,b⟩ := TrackOrigin.neverMeet e
  exact ⟨by simpa only [unpack] using congrArg erase q,a,b⟩

theorem scale (p : CTS.Program) (u : Word) :
    (board p (pack u)).P=factor u*(panel p).P :=
  TrackOrigin.scale _ _

def age (p : CTS.Program) (u : Word) :=
  (board p (pack u)).P*launch 0 u+1

theorem installed (p : CTS.Program) (u : Word) :
    Ruler.frame (input p u) (age p u)=(board p (pack u)).deck 0 u := by
  rw [input,TrackOrigin.literalRow]
  exact ((board p (pack u)).fromSeed (launch 0 u)).symm

end Rule30.DoubleRelay.Bobbin.Track.Align
