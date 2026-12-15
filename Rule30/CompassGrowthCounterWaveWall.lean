import Rule30.CompassGrowthCounterWave
import Rule30.CompassQueueFlareBack

/-!
Arm the stationary wall at the time of the completed write.
The generic blank-right inverse gives a finite patch, with
a quiet period-143 exterior at every preceding ordinary tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop.Wave
open Queue.Flare (Base Socket terminal bit)
open Ruler (frame add)

variable (x y : Nat)

def delay := 2*y+lag (layout (x+y))
def station := 8*delay x y
def target := terminal (station x y)
def edge := target x y-(layout (x+y)).aux 0
def offset := edge x y-↑(delay x y)

def destination : Row := fun i =>
  let n := station x y
  let q := layout (x+y)
  if i<left n then bit (18+(i-left n))
  else if i<terminal n then (48:Nat).testBit (i-left n).toNat
  else result q y (i-edge x y)

def seed := Queue.Flare.Back.prepare (destination x y) (edge x y+1) (delay x y)

theorem below {n : Nat} {z u : Row} (h : Socket u n)
    (b : ∀ i<terminal n, z i=u i) : Socket z n := by
  constructor
  · intro i hi
    rw [b _ (by unfold terminal;omega)]
    exact h.1 _ hi
  rw [Center.words_equal (x:=z) (y:=u) (b:=Queue.Flare.gate n)
    (fun i hi => b _ (by unfold terminal;omega))]
  exact h.2

theorem armed : Socket (destination x y) (station x y) := by
  apply below (Stop.socket (station x y) 0)
  intro i hi
  rw [Nat.add_zero] at hi
  simp only [destination,Stop.seed,Nat.add_zero,if_pos hi]

theorem high (i : Int) (h : (layout (x+y)).aux 0≤i) :
    destination x y (edge x y+i)=result (layout (x+y)) y i := by
  have a : left (station x y)+7=target x y := rfl
  have b : target x y≤edge x y+i := by unfold edge;omega
  change terminal (station x y)≤edge x y+i at b
  rw [destination,if_neg (by unfold target at a;omega),if_neg (by omega),
    show edge x y+i-edge x y=i by omega]

theorem received :
    destination x y (target x y)=(!odd y) := by
  have a := high x y _ (Int.le_refl _)
  rw [edge,Int.sub_add_cancel] at a
  exact a.trans (delivered _ y).2

theorem negative : (layout (x+y)).aux 0<0 := by
  let q := layout (x+y)
  have b : 5≤q.d.tape.e.distance (q.d.tape.i+1) := (q.d.tape.deeper 1).room
  change (0:Int)-↑(q.d.tape.e.distance (q.d.tape.i+1))<0
  omega

theorem restored :
    run (seed x y) (delay x y)=destination x y ∧
      ∀ i>offset x y+1, seed x y i=false := by
  have b : ∀ i≥edge x y+1, destination x y i=false := by
    intro i hi
    have h := negative x y
    let q := layout (x+y)
    have g := Pulse.dark (x:=Rule30.Counter.one) (j:=0)
      (fun k hk => by simp [Rule30.Counter.one,show k≠0 by omega])
      (time q (y+1) (last q)+lag q)
    rw [show i=edge x y+(i-edge x y) by omega,high x y _ (by omega),result,later,row,←add]
    exact g.2 _ (by omega)
  have e := Queue.Flare.Back.earlier b (delay x y)
  exact ⟨e.1,fun i hi => e.2 i (by unfold offset at hi;omega)⟩

theorem wall {t : Nat} (h : t≤delay x y) :
    let k := (↑(delay x y):Int)-↑t
    Base (run (seed x y) t) (left (station x y)-32*k) (18-71*k) := by
  have a : run (run (seed x y) t) (delay x y-t)=destination x y := by
    rw [←run_add,Nat.add_sub_of_le h,(restored x y).1]
  have b := (armed x y).1
  rw [←a] at b
  have e := Queue.Flare.Back.past b
  rw [show (↑(delay x y-t:Nat):Int)=↑(delay x y)-↑t by omega] at e
  exact e

theorem safe {t : Nat} (h : t≤delay x y) : ¬detector.fires (run (seed x y) t) := by
  rw [fires]
  apply (wall x y h).quiet
  · unfold left Queue.Flare.gate station
    omega
  unfold left Queue.Flare.gate
  omega

def assemble (f : Nat → Nat → Row) (r : Nat → Nat → Int) : Encoding where
  left := exterior
  right := Watched.code.right
  start _ := 6
  data u :=
    let p := Growth.operands u
    List.ofFn fun i : Fin (r p.1 p.2+2-6).toNat => f p.1 p.2 (6+↑i.val)

def code := assemble seed offset

private theorem build (f : Nat → Nat → Row) (r : Nat → Nat → Int)
    (a : ∀ i<6,f x y i=bit (12+i)) (g : ∀ i>r x y+1,f x y i=false) :
    (assemble f r).row (Growth.input x y)=f x y := by
  have p : Growth.operands (Growth.input x y)=(x,y) := by
    simp [Growth.operands,Growth.input,Pulse.parsed,Tally.digits_eq]
  funext i
  rw [Encoding.row]
  simp only [assemble,p]
  split
  · rename_i h
    rw [exterior_read,a _ h]
    congr 1
    omega
  dsimp only
  split
  · simp only [p,List.get_eq_getElem,List.getElem_ofFn]
    rw [show (6:Int)+↑(i-6).toNat=i by omega]
  rename_i h
  simp only [p,List.length_ofFn] at h
  rw [g _ (by omega)]
  simp [Watched.code,Period.read]

theorem encoded : code.row (Growth.input x y)=seed x y := by
  refine build x y seed offset ?_ (restored x y).2
  intro i hi
  have b := wall x y (Nat.zero_le _)
  simp only [run] at b
  rw [b _ (by unfold left Queue.Flare.gate station;omega)]
  exact Queue.Flare.same (by unfold left Queue.Flare.gate station;omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop.Wave
