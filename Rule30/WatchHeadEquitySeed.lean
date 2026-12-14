import Rule30.WatchHeadEquityRun

/-!
Input construction. The first U stations each have zero gain in the
timing convention of the tally tape. Run a linear preparation of
3818 U + 46 V ticks. The next marker is now exactly U−V waits away.
No command in the requested program has yet been consumed.
-/
namespace Rule30.HeadEquity
open Quad.Glider
open Quad.Glider.Tally (Machine Pending deck)
open HeadRates (shift)
open Ruler (frame)

def compile (u : Nat) (w : List Pair) (r : Nat) : Pair :=
  if r<u then (true,false)
  else if h:r-u<w.length then w[r-u]
  else (false,r%2==0)

def raw (u : Nat) (p : Tape) : Row := fun j =>
  if j< -38 then Tally.road (deck (program p)) 0 (j+38)
  else if j<0 then (Tally.head false).testBit (j+38).toNat
  else Quad.Hidden.bank (marks u) j

def seed (u v : Nat) (w : List Pair) := run (raw u (compile u w)) (start u v).time

def extra (u : Nat) (w : List Pair) := w.length+((u+w.length)%2)
def bottom (u v : Nat) (w : List Pair) :=
  edge u-5048*↑(extra u w)+↑(start u v).time
def top (u v : Nat) := (start u v).time+372*(u+4)

theorem base (u : Nat) (p : Tape) :
    High (raw u p) u ∧ Machine (raw u p) (-38) false (deck (program p)) := by
  constructor
  · intro j hj
    rw [raw,if_neg (by omega),if_neg (by omega)]
  constructor
  · intro i hi
    change i<38 at hi
    rw [raw,if_neg (by omega),if_pos (by omega),show (-38+↑i+38:Int).toNat=i by omega]
  apply Tally.Bank.of_road
  intro j hj
  rw [raw,if_pos hj,show j- -38=j+38 by omega]
  rfl

variable (u v : Nat) (w : List Pair)

theorem sectionTime : Tally.elapsed (program (compile u w)) u=3864*u := by
  have a (i : Nat) (h : i≤u) : Tally.elapsed (program (compile u w)) i=3864*i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e : program (compile u w) i=.sense true false := by
        rw [program,compile,if_pos (by omega)]
      rw [Tally.elapsed,ih (by omega),e,show (Tally.Op.sense true false).ticks=3864 by decide]
      omega
  exact a _ (Nat.le_refl _)

theorem initial (a : v≤u) :
    Engine (seed u v w) u (compile u w) (start u v) := by
  let p := compile u w
  obtain ⟨h,m⟩ := base u p
  have e : Tally.elapsed (program p) u=(start u v).time+46*(start u v).gap := by
    rw [sectionTime]
    unfold State.gap State.time start
    simp only
    omega
  have b := m.bank.skipOp (p:=program p) u
  have l := remaining (m.run u) b (by decide) e (by rw [State.phase];omega)
  exact ⟨State.initial a,h.returned _ (by rw [State.phase];omega),l⟩

theorem running (a : v≤u) (i : Nat) :
    let p := compile u w
    let s := start u v
    Engine (run (seed u v w) (s.elapsed p i)) u p (s.visit p i) :=
  (initial u v w a).run i

theorem installed (h : v≤u) (i : Nat) (g : i<w.length) :
    let k := edge u-5048*↑(i+1:Nat)+2524+↑(start u v).time
    Tally.Stored (seed u v w) k (.probe w[i].1 w[i].2) false := by
  have z := (initial u v w h).low.bank (2*i)
  have d : cards (compile u w) u (2*i)=.probe w[i].1 w[i].2 := by
    rw [cards,Tally.deck,if_pos (by omega),show 2*i/2=i by omega,Tally.tail,program,
      compile,if_neg (by omega)]
    simp [show u+i-u=i by omega,g,Tally.Op.first]
  rw [show (start u v).r=u from rfl,d] at z
  dsimp only
  intro l hl
  have f := z l hl
  rw [shift,show Tally.slot (edge u) (2*i)+↑l+↑(start u v).time=
    edge u-5048*↑(i+1:Nat)+2524+↑(start u v).time+↑l by
      rw [Tally.slot];omega] at f
  exact f

theorem exteriors (h : v≤u) (i : Int) :
    (i<bottom u v w → seed u v w i=Tally.left (i-bottom u v w)) ∧
    (↑(top u v)≤i → seed u v w i=Quad.Hidden.bank Quad.Hidden.blank (i-↑(top u v))) := by
  have a := initial u v w h
  constructor
  · intro hi
    have g := a.low.bank.skipOp (p:=Tally.tail (program (compile u w)) u) (extra u w)
    have e : Tally.tail (program (compile u w)) (u+extra u w)=Tally.fill := by
      funext k
      rw [Tally.tail,program,compile,if_neg (by omega),dif_neg (by unfold extra;omega),
        Tally.fill,show (u+extra u w+k)%2=k%2 by unfold extra;omega]
    rw [Tally.tail_add,e,show (start u v).r=u from rfl] at g
    have t := g.read (i-↑(start u v).time) (by unfold bottom at hi;omega)
    rwa [shift,Int.sub_add_cancel,show i-↑(start u v).time-(edge u-5048*↑(extra u w))=
      i-bottom u v w by unfold bottom;omega] at t
  intro hi
  have z : ∀ j,j<0 ∨ ↑(u+4:Nat)≤j → marks u j=false := by
    intro j hj
    rw [marks,decide_eq_false_iff_not];omega
  have k := a.high (i-↑(start u v).time) (by unfold top at hi;omega)
  rw [shift,Int.sub_add_cancel,Quad.Hidden.finite z _ (by unfold top at hi;omega)] at k
  have f (n : Nat) (j : Int) : Quad.Hidden.bank Quad.Hidden.blank (j+372*↑n)=
      Quad.Hidden.bank Quad.Hidden.blank j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show j+372*↑(n+1:Nat)=j+372*↑n+372 by omega,Quad.Hidden.periodic,ih]
  rw [k,show i-↑(start u v).time=i-↑(top u v)+372*↑(u+4:Nat) by unfold top;omega,f]

end Rule30.HeadEquity
