import Rule30.CompassBellApertureSevenSoundPortRivetLoopLoad

/-! Fixed exteriors for every finite request mask. The input
width can be supplied as a bound. It does not select a launch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Loop

def Short (q : Requests) (k : Nat) := ∀i,k≤i → q i=false
def radius (k : Nat) := 4047+2444*(k/94)
def left (k : Nat) : Int := 1-↑(radius k)
def patch (k : Nat) (q : Requests) :=
  List.ofFn fun i : Fin (radius k+11) => load q (left k+↑i.val)

def code (build : List Bool → Requests) (size : List Bool → Nat) : Encoding where
  left := outside
  right := ⟨[false],by decide⟩
  start w := left (size w)
  data w := patch (size w) (build w)

variable {q : Requests} {k : Nat} {i : Int} {w : List Bool}

theorem distance (k : Nat) : 26*k≤radius k ∧ radius k≤4047+26*k := by
  unfold radius
  omega

theorem safeWest (h : Short q k) (g : i<left k) : load q i=base i := by
  rw [load,if_neg]
  rintro ⟨e,a⟩
  have u := (distance k).1
  exact Bool.false_ne_true ((h (index i) (by unfold pin date left at *;omega)).symm.trans a)

theorem fixedLeft (h : Short q k) (g : i<left k) :
    outside.read (left k-i-1).toNat=load q i := by
  rw [safeWest h g]
  let j := (left k-i-1).toNat
  obtain ⟨n,rfl⟩ : ∃ n : Nat,i= -↑(radius k+n:Nat) := ⟨j,by unfold j left at *;omega⟩
  rw [show (left k- -↑(radius k+n:Nat)-1).toNat=n by unfold left;omega]
  rw [exterior,column,column,radius,show 4047+2444*(k/94)+n=4047+(2444*(k/94)+n) by omega,
    ←wrapped n,←wrapped (2444*(k/94)+n),show (2444*(k/94)+n)%2444=n%2444 by omega]

theorem fixedRight (q : Requests) (g : i>11) : load q i=false := by
  rw [load,if_neg (by unfold pin;omega),base,board,if_neg (by omega),if_neg (by omega)]
  simp [paper]

theorem encoded (build : List Bool → Requests) (size : List Bool → Nat)
    (h : Short (build w) (size w)) :
    (code build size).row w=load (build w) := by
  funext i
  rw [Encoding.row]
  simp only [code,patch,List.length_ofFn]
  split
  · rename_i g
    exact fixedLeft h g
  next g =>
    split
    · rw [List.get_eq_getElem,List.getElem_ofFn,
        show left (size w)+↑(i-left (size w)).toNat=i by omega]
    next a =>
      rw [fixedRight _ (by unfold left at *;omega)]
      simp [Period.read]

def mask (v : List Bool) : Requests := paper v

theorem ends (v : List Bool) : Short (mask v) v.length := by
  intro i l
  rw [mask,paper,List.getElem?_eq_none l]
  rfl

def literal := code mask List.length

theorem raw (v : List Bool) : literal.row v=load (mask v) := encoded _ _ (ends v)

theorem empty : literal.row []=base := by
  rw [raw]
  exact idle (fun i=>by simp [mask,paper])

end Loop

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
