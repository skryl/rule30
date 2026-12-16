import Rule30.PentaTollEastStrikeGridFifoSerialProtected

/-! A full-speed move is also excluded for the active paired data
at an even time. The two easternmost ones alternate between 11 and
01 along the moving edge. The masked first push requires 01. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Mask
open DoubleRelay.Bobbin
open scoped List
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 740

theorem leading {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
    (u : List α) (e : u≠[]) : [false] <+: a.input c u := by
  obtain ⟨x,w,rfl⟩ := List.exists_cons_of_ne_nil e
  rw [Track.Alphabet.input,Track.Alphabet.raw,Track.mark,List.cons_append,Track.Alphabet.tape,
    List.flatMap_cons]
  have h : Track.Z 1 <+: a.block c (a.program c) (.cell true x) :=
    Track.frame_left _ (a.positive (by simp))
  exact h.trans (List.prefix_append _ _)

theorem begins {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m)) :
    (Weave.input (Edge.source p s)).head?=some true := by
  have h : [false] <+: Edge.source p s := leading _ _ _ (Weave.Counter.Small.present _)
  obtain ⟨w,r⟩ := h
  rw [←r];rfl

theorem nextPair (tail : Word) :
    ∃v,scan .fresh (true::false::false::true::tail)=[false,true]++true::v :=
  ⟨true::scan (.rest true 11) tail,rfl⟩

def pushed (u : Word) := packed u++[false,true]

theorem push (u : Word) (e : (Weave.input u).head?=some true) :
    ∃h v,h.length=64 ∧ compiler.step (encode (Weave.input u))=h++pushed u++true::v := by
  have c : Frame.act (some false) (Weave.input u)=Weave.input u++[false] := by
    generalize Weave.input u=w at *
    rcases w with _|⟨(_|_),w⟩
    · contradiction
    · simp at e
    rfl
  rw [encode,one,Frame.Table.encode,Front.table.next _ _ _ Front.table.positive,
    Front.starts,e,c,show Front.table.d=56 from rfl,layout]
  let log := (Frame.trace (some false) (some true)++[true]).tail
  have a : Frame.letters [false]++false::(Frame.trace (some false) (some true)++[true])=
      true::false::false::true::log := rfl
  obtain ⟨v,q⟩ := nextPair log
  refine ⟨Frame.header 56 (Front.table.index 1) (Weave.input u++[false]).head?,v,Frame.sizeHeader _ _ _,?_⟩
  rw [a,q,pushed,List.append_assoc,List.append_assoc]

theorem projection {x : Row} {u : Word} (e : (Weave.input u).head?=some true)
    (h : Window.Slice x 0 (compiler.step (encode (Weave.input u)))) :
    Window.Slice x 64 (pushed u) := by
  obtain ⟨a,b,l,g⟩ := push u e
  rw [g] at h
  have z := Front.middle h
  rw [l] at z
  exact z

theorem penultimate {x : Row} {r : Int} (e : Window.Edge x r) (t : Nat) :
    run x (2*t) (r+↑(2*t:Nat)-1)=x (r-1) := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    have a (y : Row) (k : Int) (l : Window.Edge y k) : Rule30.step y k= !y (k-1) := by
      rw [Rule30.step,l k (by omega),decide_eq_true rfl,Rule30.localRule,Bool.true_or]
      simp
    have b := e.travel (2*t)
    have c := e.travel (2*t+1)
    rw [Nat.mul_succ,show r+↑(2*t+2:Nat)-1=r+↑(2*t+1:Nat) by omega,run,a _ _ c,
      show r+↑(2*t+1:Nat)-1=r+↑(2*t:Nat) by omega,run,a _ _ b,ih,Bool.not_not]

theorem high {x : Row} {u : Word} (h : Window.Tape x (encode (Weave.input u))) (k : Nat) :
    run x (2*k) (64+(packed u).length+↑(2*k:Nat))=true := by
  rw [coded] at h
  have e := h.endBit
  rw [List.length_append,Frame.sizeHeader,List.length_append,
    show (↑(8+56+((packed u).length+[true,true].length):Nat)-1:Int)=
      64+(packed u).length+1 by simp;omega] at e
  let b := Frame.header 56 0 (Weave.input u).head?
  have a : Window.Slice x 0 ((b++packed u)++[true,true]) := by
    rw [List.append_assoc];exact h.data
  have d := Edge.suffixBits a 0 (by decide)
  rw [List.length_append,Frame.sizeHeader,show (0:Int)+↑(0:Nat)+↑(8+56+(packed u).length:Nat)=
    64+(packed u).length by omega] at d
  rw [show (64:Int)+(packed u).length+↑(2*k:Nat)=
    64+(packed u).length+1+↑(2*k:Nat)-1 by omega,penultimate e,Int.add_sub_cancel]
  exact Option.some.inj d

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Mask
