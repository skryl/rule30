import Rule30.CompassBellApertureSevenSoundPortMeetCode
import Rule30.CompassTriadFinite

/-! Predicting the verdict from raw physical bits. Even when both
input lengths are bounded in advance, each side has to send at
least r+1 distinguishable states to the other. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)

variable {r k : Nat}

theorem length (r m n : Nat) :
    ((padded r).data (input m n)).length=leftSize r+rightSize r := by
  rw [splitPatch,western,eastern,List.length_append,List.length_ofFn,List.length_ofFn]

theorem westStates (state : Nat → Fin k) (predict : Fin k → Nat → Bool)
    (ok : ∀m≤r,∀n≤r,predict (state m) n=true ↔ n<m) : r+1≤k := by
  apply Triad.numbers (fun i=>(state i).val) _ _ (fun i _=>(state i).isLt)
  intro i j h l g
  have e : state i=state j := Fin.ext g
  have f := ok i (by omega) i (by omega)
  have u := ok j (by omega) j (by omega)
  rw [e,ok j (by omega) i (by omega)] at f
  rw [←e,ok i (by omega) j (by omega)] at u
  omega

theorem eastStates (state : Nat → Fin k) (predict : Nat → Fin k → Bool)
    (ok : ∀m≤r,∀n≤r,predict m (state n)=true ↔ n<m) : r+1≤k := by
  apply Triad.numbers (fun i=>(state i).val) _ _ (fun i _=>(state i).isLt)
  intro i j h l g
  have e : state i=state j := Fin.ext g
  have f := ok i (by omega) i (by omega)
  have u := ok j (by omega) j (by omega)
  rw [e,ok i (by omega) j (by omega)] at f
  rw [←e,ok j (by omega) i (by omega)] at u
  omega

theorem bothWays (r k : Nat) (initial : Fin k) (read : Fin k → Bool → Fin k)
    (accept : Fin k → Bool) (reverse : Bool)
    (ok : ∀m≤r,∀n≤r,
      let bits := (padded r).data (input m n)
      accept ((if reverse then bits.reverse else bits).foldl read initial)=true ↔
      Sound.alarmBit.eventually ((padded r).row (input m n))) : r+1≤k := by
  cases reverse
  · apply westStates (r:=r) (fun i=>(western r i).foldl read initial)
      (fun s n=>accept ((eastern r n).foldl read s))
    intro m h n l
    have a := ok m h n l
    simpa only [splitPatch,Bool.false_eq_true,if_false,List.foldl_append,fixed h l,exact] using a
  apply eastStates (r:=r) (fun i=>(eastern r i).reverse.foldl read initial)
    (fun m s=>accept ((western r m).reverse.foldl read s))
  intro m h n l
  have a := ok m h n l
  simpa only [splitPatch,if_true,List.reverse_append,List.foldl_append,fixed h l,exact] using a

theorem nonregular (k : Nat) (initial : Fin k) (read : Fin k → Bool → Fin k)
    (accept : Fin k → Bool) (reverse : Bool) :
    ¬∀m n,
      let bits := code.data (input m n)
      accept ((if reverse then bits.reverse else bits).foldl read initial)=true ↔
      Sound.alarmBit.eventually (code.row (input m n)) := by
  intro ok
  suffices h : k+1≤k by omega
  have p (m n : Nat) : code.data (input m n)=western m m ++ eastern n n := by
    simp only [code,layout,parsed,patch]
  cases reverse
  · apply westStates (r:=k) (fun i=>(western i i).foldl read initial)
      (fun s n=>accept ((eastern n n).foldl read s))
    intro m _ n _
    simpa only [p,Bool.false_eq_true,if_false,List.foldl_append,installed,exact] using ok m n
  apply eastStates (r:=k) (fun i=>(eastern i i).reverse.foldl read initial)
    (fun m s=>accept ((western m m).reverse.foldl read s))
  intro m _ n _
  simpa only [p,if_true,List.reverse_append,List.foldl_append,installed,exact] using ok m n

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
