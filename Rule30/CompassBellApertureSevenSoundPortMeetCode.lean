import Rule30.CompassBellApertureSevenSoundPortMeetWrites

/-! A finite encoding of two literal stack tapes separated by 00.
Each field depends only on its own count and optional local padding.
The position of the seam is fixed, even with no padding. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
open Watched.Control.Seven.Edge Packet
open Sound.Port (West)
open Stride (lane lowerMany)

def input (m n : Nat) := Spool.stack m ++ false::false::Spool.stack n
def unpack : List Bool → Nat × Nat
  | true::false::w =>
    let u := unpack w
    (u.1+1,u.2)
  | false::false::w => (0,w.length/2)
  | _ => (0,0)

def first (r : Nat) : Int := 1-↑(leftSize r)
def western (r m : Nat) := List.ofFn fun i : Fin (leftSize r)=>west m (first r+↑i.val)
def eastern (s n : Nat) := List.ofFn fun i : Fin (rightSize s)=>east n (1+↑i.val)
def patch (r s m n : Nat) := western r m ++ eastern s n

def layout (size : List Bool → Nat × Nat) : Encoding where
  left := Canal.wall
  right := ⟨[false],by decide⟩
  start w := first (size w).1
  data w := patch (size w).1 (size w).2 (unpack w).1 (unpack w).2

def code := layout unpack
def padded (r : Nat) := layout (fun _=>(r,r))

variable {m n r s : Nat} {i : Int}

theorem parsed (m n : Nat) : unpack (input m n)=(m,n) := by
  induction m with
  | zero => simp [input,Spool.stack,unpack,Spool.stackSize]
  | succ m ih =>
    rw [input,Spool.stack,List.cons_append,List.cons_append,unpack]
    rw [input] at ih
    rw [ih]

theorem tail (h : m≤r) : Lower (west m) (-↑(leftSize r)) 0 := by
  have a := lowerMany (leftTail m) (1677*(r-m))
  rw [show -↑(leftSize m)-(41:Int)*↑(1677*(r-m):Nat)= -↑(leftSize r) by unfold leftSize;omega] at a
  exact a.phase (by omega)

theorem encoded (size : List Bool → Nat × Nat) (e : size (input m n)=(r,s))
    (h : m≤r) (l : n≤s) : (layout size).row (input m n)=row m n := by
  funext i
  rw [Encoding.row]
  simp only [layout,parsed,e,patch,western,eastern,List.length_append,List.length_ofFn]
  by_cases a : i<first r
  · have b := tail h (first r-i-1).toNat
    rw [show -↑(leftSize r)-↑(first r-i-1).toNat=i by unfold first at *;omega] at b
    rw [if_pos a,wall_read,(sides m n).1 _ (by unfold first at a;omega),b]
  rw [if_neg a]
  split
  · rename_i u
    rw [List.get_eq_getElem]
    simp only [parsed,e]
    by_cases b : i≤0
    · rw [List.getElem_append_left (by simp only [List.length_ofFn,parsed,e];unfold first at *;omega),
        List.getElem_ofFn,(sides m n).1 _ b,show first r+↑(i-first r).toNat=i by omega]
    rw [List.getElem_append_right (by simp only [List.length_ofFn,parsed,e];unfold first at *;omega),
      List.getElem_ofFn]
    simp only [List.length_ofFn,parsed,e,(sides m n).2 i (by omega),
      show (1:Int)+↑((i-first r).toNat-leftSize r:Nat)=i by unfold first at *;omega]
  next f =>
    rw [(sides m n).2 _ (by unfold first at *;omega),
      rightTail n (by unfold first rightSize at *;omega)]
    simp [Period.read]

theorem installed (m n : Nat) : code.row (input m n)=row m n :=
  encoded unpack (parsed m n) (by omega) (by omega)

theorem fixed (h : m≤r) (l : n≤r) : (padded r).row (input m n)=row m n :=
  encoded (fun _=>(r,r)) rfl h l

theorem splitPatch (r m n : Nat) :
    (padded r).data (input m n)=western r m ++ eastern r n := by
  simp only [padded,layout,parsed,patch]

theorem uniform (m n : Nat) :
    Halts stepPair win (start m n) ↔ Sound.alarmBit.eventually (code.row (input m n)) := by
  rw [installed,race]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meet
