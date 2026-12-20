import Rule30.BobbinLogicReturnRaceExchange

/-! Exact addition via two independently loaded programs. One side
reports its next bit. The other selects the carry and replies with
the sum bit. The first side installs that bit in a pending write.
All carries and pending writes are selected on the actual orbit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Race.Add
open HiddenTile.Ivy.Fifo (line)
open Exchange (transmit listenLeft listenRight)
open Reel (ticks)
set_option Elab.async false

def value : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat+2*value bs

def digit (c b a : Bool) := (c ^^ b) ^^ a
def carry (c b a : Bool) := (a && b) || (a && c) || (b && c)

theorem full (c b a : Bool) :
    (digit c b a).toNat+2*(carry c b a).toNat=a.toNat+b.toNat+c.toNat := by
  decide +revert

def west (u : Tape) : List Bool → Tape
  | [] => u
  | a::as => transmit a (listenLeft (fun d => west (Merge.left d u) as))

def east (c : Bool) : List Bool → Tape
  | [] => ticks 1 c.toNat
  | b::bs => listenRight (fun a => transmit (digit c b a) (east (carry c b a) bs))

theorem column (u : Tape) (a b c : Bool) (as bs : List Bool) :
    turns (Exchange.pair (west u (a::as)) (east c (b::bs))) 12=
      Exchange.pair (west (Merge.left (digit c b a) u) as) (east (carry c b a) bs) :=
  Exchange.both a (fun d => west (Merge.left d u) as)
    (fun i => east (carry c b i) bs) (digit c b)

theorem compute (u : Tape) (c : Bool) (as bs : List Bool) (e : as.length=bs.length) :
    turns (Exchange.pair (west u as) (east c bs)) (41*as.length)=
      Merge.bank u (value as+value bs+c.toNat) [] := by
  induction as generalizing u c bs with
  | nil =>
    cases bs with
    | nil => rw [Merge.bank,List.append_nil,value,Nat.zero_add];rfl
    | cons => contradiction
  | cons a as ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      rw [List.length_cons,show 41*(as.length+1)=12+41*as.length+29 by omega,
        turns.add,turns.add,column,ih _ _ _ (Nat.succ.inj e),
        Merge.writeLeft _ _ _ (Merge.empty true).2,value,value]
      have h := full c b a
      congr 1
      omega

def load (u : Tape) (as bs : List Bool) :=
  Exchange.pair (west (Merge.key u) as) (east false bs)

def literal (u : Tape) (as bs : List Bool) :=
  Energy.literal 4 (load u as bs).ones

theorem installed (u : Tape) (as bs : List Bool) :
    scan 0 (literal u as bs)=load u as bs :=
  Energy.install _ _

theorem selected (u : Tape) (as bs : List Bool) (e : as.length=bs.length) :
    turns (load u as bs) (41*as.length+6)=Scale.start u (value as+value bs) := by
  rw [load,turns.add,compute _ _ _ _ e,Merge.handoff]
  rfl

theorem binary (u : Tape) (as bs : List Bool) (e : as.length=bs.length) :
    let w := literal u as bs
    Fifo.read w (stamp w (41*as.length+6))=Scale.start u (value as+value bs) := by
  dsimp only
  rw [Fifo.exact,installed,selected _ _ _ e]

theorem verdict (f : Digit → Bool) (as bs : List Bool) (e : as.length=bs.length) :
    let w := literal (trial f) as bs
    (∃t,line source w t=[]) ↔ f (phase (value as+value bs))=true := by
  dsimp only
  rw [Fifo.halt,installed,Depth.drop _ (41*as.length+6),selected _ _ _ e,Depth.drop _ 21]
  exact (test _ _).verdict

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Race.Add
