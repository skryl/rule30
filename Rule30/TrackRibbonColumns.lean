import Rule30.TrackRibbonPins

/-! At each group the incoming parity is the parity of the number
of X records emitted so far. Both successor channels are raw cells.
Concatenation is only a way of specifying the source tape. -/
namespace Rule30.TrackRibbon
open Watched.Control.Seven.Edge.Sound.RelayGate
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

def burst (gs : List Group) := (gs.map useful).flatMap (Track.emit program)
def sift : Bool → Word → Word
  | _,[] => []
  | false,b::w => b :: sift true w
  | true,_::w => sift false w

theorem even (w : Word) : sift false w=Track.thin w := by
  induction w using Track.thin.induct with
  | case1 => rfl
  | case2 a => rfl
  | case3 a b w ih => rw [sift,sift,ih,Track.thin]

theorem pair (a p : Bool) (w : Word) :
    sift p (Track.emit program a ++ w)=retained a p ++ sift (p ^^ !a) w := by
  cases a <;> cases p <;> rfl

def add (x y : Triple) : Triple := (x.1++y.1,x.2.1++y.2.1,x.2.2++y.2.2)
def report (w : Word) (p : Bool) : Triple :=
  (Weave.input w,TrackKiln.ledger w,Weave.input (sift p w))

theorem join (g : Group) (gs : List Group) (p : Bool) :
    add (expected (useful g) p) (report (burst gs) (p ^^ !useful g))=report (burst (g::gs)) p := by
  have e : burst (g::gs)=Track.emit program (useful g) ++ burst gs := rfl
  rw [e,add,expected,report,report,pair]
  simp only [Weave.input,TrackKiln.ledger,List.flatMap_append]

/-- Ordinary measurements use delay zero. A positive delay is for
comparison with a diagnostic restart after a single changed cell. -/
def frameAt (x : Row) (delay n j : Nat) : Row := fun i =>
  run x (Fold.letter j-delay) (i- -(Fold.address n j+1))

def collect (x : Row) (delay n : Nat) : Nat → Nat → Triple
  | _,0 => ([],[],[])
  | j,k+1 => add (banks (probe (frameAt x delay n (j+4)))) (collect x delay n (j+8) k)

def data (x : Row) (n : Nat) : Nat → Nat → Word
  | _,0 => []
  | j,k+1 => focus x n j (-1) :: data x n (j+2) k

variable {x : Row} {n j : Nat} {v : Word} {p b a : Bool} {g : Group}

theorem Posted.pins (h : Posted x n j (a::v) p) :
    banks (probe (focus x n j))=expected a p := by
  obtain ⟨s,r,q,rfl⟩ := h
  exact TrackRibbon.pins (w:=false::false::false::false::(Fold.stream v++[true])) r q

theorem Posted.first (h : Posted x n j (a::v) p) : focus x n j (-1)=a :=
  congrArg Prod.fst h.read

theorem Posted.record (h : Posted x n j (block g ++ v) p) :
    banks (probe (focus x n (j+4)))=expected (useful g) p := by
  let pre := [g.1,g.1,g.2.1,g.2.1]
  let rest := useful g::true::g.2.2.2::g.2.2.2::v
  have r : Posted x n j (pre++rest) p := h
  have z := r.skip
  have a : Fold.parity pre=false := by
    unfold pre
    cases g.1 <;> cases g.2.1 <;> rfl
  rw [a,Bool.xor_false] at z
  exact z.pins

theorem Posted.all (gs : List Group) (h : Posted x n j (feed gs b) p) :
    collect x 0 n j gs.length=report (burst gs) p := by
  induction gs generalizing j p with
  | nil => cases p <;> rfl
  | cons g gs ih =>
    have z : Posted x n j (block g ++ feed gs b) p := h
    rw [List.length_cons,collect,ih z.group.2,
      show frameAt x 0 n (j+4)=focus x n (j+4) from rfl,z.record,join]

theorem Posted.inlet (gs : List Group) (h : Posted x n j (feed gs b) p) :
    data x n j (4*gs.length+1)=input gs b := by
  induction gs generalizing j p with
  | nil =>
    have u : Posted x n j (b::[b]) p := h
    change [focus x n j (-1)]=[b]
    rw [u.first]
  | cons g gs ih =>
    rcases g with ⟨a,c,d,e⟩
    let w := feed gs b
    have f : Posted x n j (a::a::c::c::d::true::e::e::w) p := h
    have g := Posted.skip (u:=[a,a]) (v:=c::c::d::true::e::e::w) f
    have q := Posted.skip (u:=[c,c]) (v:=d::true::e::e::w) g
    have r := Posted.skip (u:=[d,true]) (v:=e::e::w) q
    have s := Posted.skip (u:=[e,e]) (v:=w) r
    rw [List.length_cons,show 4*(gs.length+1)+1=4*gs.length+1+1+1+1+1 by omega]
    rw [data,data,data,data,f.first]
    change a::focus x n (j+[a,a].length) (-1)::_=_
    rw [g.first]
    exact congrArg (fun z => a::c::z)
      (show focus x n (j+2+2) (-1)::focus x n (j+2+2+2) (-1)::
        data x n (j+2+2+2+2) (4*gs.length+1)=d::e::input gs b from
          congr (congrArg List.cons q.first) (congr (congrArg List.cons r.first) (ih s)))

theorem after (x : Row) (delay n j k : Nat) (l : delay≤Fold.letter j) :
    collect (run x delay) delay n j k=collect x 0 n j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    have a : frameAt (run x delay) delay n (j+4)=frameAt x 0 n (j+4) := by
      funext i
      rw [frameAt,frameAt,←run_add,Nat.add_sub_of_le (by unfold Fold.letter at *;omega),Nat.sub_zero]
    rw [collect,collect,a,ih _ (by unfold Fold.letter at *;omega)]

end Rule30.TrackRibbon
