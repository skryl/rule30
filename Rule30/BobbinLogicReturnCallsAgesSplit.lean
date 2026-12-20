import Rule30.BobbinLogicReturnCallsAgesCycle

/-! Recover both words of an echo test program from the single folded
empty-stack word. The same tape, prefixed by one true bit, has to yield
81 separating twos instead of three. Its longest common suffix with
the given word tells us the position of the original separator. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Seed
open HiddenTile.Ivy.Fifo (Word)
open Tail
set_option Elab.async false
set_option maxRecDepth 12000

def common : Tape → Tape → Tape
  | [],_ => []
  | _,[] => []
  | a::u,b::v => if a=b then a::common u v else []

theorem common.same (s u v : Tape) : common (s++u) (s++v)=s++common u v := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [List.cons_append,List.cons_append,common,if_pos rfl,ih,List.cons_append]

theorem common.first {w : Tape} (h : ¬Edge.Ends w [2]) (v : Tape) :
    common w.reverse (2::v)=[] := by
  cases y : w.reverse with
  | nil => rfl
  | cons i u =>
    have e : i≠2 := by
      intro t
      apply h
      refine ⟨u.reverse,?_⟩
      rw [←List.reverse_reverse w,y,t,List.reverse_cons]
    rw [common,if_neg e]

def packed (c : Program) (n : Nat) := c.middle ++ Reel.ticks 2 n ++ c.last
def agreed (x y : Tape) := (common x.reverse y.reverse).reverse

theorem boundary (c : Program) (h : ¬Edge.Ends c.middle [2]) :
    agreed (packed c 3) (packed c 81) = Reel.ticks 2 3 ++ c.last := by
  let k := Reel.ticks 2 3 ++ c.last
  let s := Reel.ticks 2 77
  have a : packed c 3=c.middle++k := List.append_assoc _ _ _
  have b : packed c 81=(c.middle++(s++[2]))++k := by
    rw [packed,show 81=78+3 by rfl,Reel.ticks_add,
      show Reel.ticks 2 78=s++[2] from Action.rep.back _ _]
    simp only [List.append_assoc,k]
  rw [agreed,a,b,List.reverse_append (as:=c.middle) (bs:=k),
    List.reverse_append (as:=c.middle++(s++[2])) (bs:=k),common.same,
    List.reverse_append (as:=c.middle) (bs:=s++[2]),
    List.reverse_append (as:=s) (bs:=[2])]
  change (k.reverse ++ common c.middle.reverse (2::_)).reverse=_
  rw [common.first h,List.append_nil,List.reverse_reverse]

def unpack (x y : Tape) : Program :=
  let k := agreed x y
  ⟨x.take (x.length-k.length),k.drop 3⟩

theorem unpacked (c : Program) (h : ¬Edge.Ends c.middle [2]) :
    unpack (packed c 3) (packed c 81)=c := by
  rw [unpack,boundary c h]
  try dsimp only
  rw [packed,List.append_assoc,List.length_append,Nat.add_sub_cancel,List.take_left,
    List.drop_left' (Reel.ticks_size 2 3)]

def front (x : Word) := units (value (full x))

theorem board_eq (c : Program) (x y : Word) :
    board c x y = ⟨3,front x ++ packed c (value (full y.reverse))⟩ := by
  simp only [board,Tail.loaded,front,packed,List.append_assoc]

def trial (x : Tape) :=
  (turns ⟨3,front [true] ++ x⟩ 162).ones.drop (front []).length

def echoTest (x : Tape) := unpack x (trial x)

theorem recover {c : Block} {u : Program} (g : Echoes c u) :
    echoTest (packed c.test 3)=c.test := by
  have h := Valid.consume g true [] []
  rw [board_eq,board_eq] at h
  change turns ⟨3,front [true] ++ packed c.test 3⟩ 162 =
    ⟨3,front [] ++ packed c.test 81⟩ at h
  rw [echoTest,trial,h]
  try dsimp only
  rw [List.drop_left]
  exact unpacked c.test (Edge.echoes g).1.1

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Seed
