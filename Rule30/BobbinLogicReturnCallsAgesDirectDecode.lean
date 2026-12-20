import Rule30.BobbinLogicReturnCallsAgesDirectForm

/-! Without delimiters or explicit positions, one idle-stack
concatenation still uniquely determines the two normalized echo
words. The trial is a theorem about a controller, outside its run. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
open Tail (Program)
open Action (act below)
set_option Elab.async false
set_option maxRecDepth 12000

variable {c t : Program}

theorem afterFirst {s t a b : Tape} {i j : Digit}
    (h : SendsTo (i::s) a (j::t) b) : SendsTo s (send i a).ones t b :=
  ⟨(List.cons.inj h.1).2,h.2⟩

theorem incompatible {v : Tape} (a : Edge.Ends v unitWord) (h : Same v []) : False := by
  obtain ⟨w,e⟩ := a
  rw [Same,e,send.append,send.nil] at h
  have d := congrArg State.ones h
  change (send 0 w).ones++(send (send 0 w).write unitWord).ones=[] at d
  exact List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp d).2

theorem blocked (g : Echoes c t) : ¬Edge.Ends (image c.middle) [2] := by
  intro z
  obtain ⟨u,h⟩ := z
  have x : Edge.Ends (send 3 c.middle).ones [0] := by
    rw [translate,h,Normal.move,List.map_append]
    exact ⟨_,rfl⟩
  have a : SendsTo (3::Unframed.sourceEnd) c.middle (4::Unframed.targetEnd) [] :=
    (g none).1
  have h := afterFirst a
  obtain ⟨s,k⟩ := Unframed.carryTail
  apply incompatible _ h.2
  exact Edge.edge k ⟨h.1,rfl⟩ x

def trial (w : Tape) :=
  let start := pre (send 3 unitWord).ones ⟨4,w⟩
  Normal.move 2 (turns start 81).ones

theorem replaced (g : Echoes c t) :
    trial (mix c)=image c.middle++[2]++Normal.move 1 (image c.last) := by
  have f := format g
  have r := Valid.consume (echoValid g) true [] []
  change turns (send 3 (unitWord++c.middle++[]++c.last)) 81=
    send 3 ([]++c.middle++[2]++c.last) at r
  rw [List.nil_append,List.append_nil,List.append_assoc,send.append,
    show (send 3 unitWord).write=0 by rfl,joined f] at r
  rw [trial,r,translate]
  change Normal.move 2 (Normal.move 3 (image (c.middle++[2]++c.last)))=_
  rw [opposite 2 3 (by decide),image,inserted f]

theorem cut (g : Echoes c t) :
    Seed.agreed (mix c) (trial (mix c))=Normal.move 1 (image c.last) := by
  rw [replaced g,mix,Seed.agreed,List.reverse_append,
    List.reverse_append (as:=image c.middle++[2]) (bs:=Normal.move 1 (image c.last)),
    Seed.common.same,List.reverse_append (as:=image c.middle) (bs:=[2])]
  change ((Normal.move 1 (image c.last)).reverse ++
    Seed.common (image c.middle).reverse (2::_)).reverse=_
  rw [Seed.common.first (blocked g),List.append_nil,List.reverse_reverse]

def unpack (w : Tape) : Program :=
  let z := Seed.agreed w (trial w)
  ⟨Seed.trim z.length w,Normal.move 4 z⟩

def normalized (c : Program) : Program := ⟨image c.middle,image c.last⟩

theorem unpacked (g : Echoes c t) : unpack (mix c)=normalized c := by
  rw [unpack,cut g,mix,Seed.trim_append,opposite 4 1 (by decide)]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
