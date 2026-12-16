import Rule30.PentaTollSwiftSimulation

/-! The word in the current frame can be read from finitely many
eastern cells, with no phase bit or other auxiliary memory needed.
A periodic eastern tail remains periodic beyond the expanding input. -/
namespace Rule30.Penta.Toll.Swift
set_option Elab.async false
variable {x y : Row} {p : Program} {d j : Nat}

def eastWord (x : Row) (n : Nat) := List.ofFn (fun i : Fin n => x (8+↑i.val))

theorem eastLength (x : Row) (n : Nat) : (eastWord x n).length=n := List.length_ofFn

theorem common (e : Fits x p) (f : Fits y p) : Idle.Near 8 x y := by
  change Ready x p 0 (false,false) at e
  change Ready y p 0 (false,false) at f
  intro i l
  by_cases a : i<0
  · exact (e.base _ a).trans (f.base _ a).symm
  have b := (e.data i.toNat (by omega)).symm.trans (f.data i.toNat (by omega))
  rwa [show (0:Int)+↑i.toNat=i by omega] at b

theorem splice (r : Repeats p d) (e : Fits x p) (east : Period) (n : Nat) :
    Idle.Near (n+8) ((input p d east).row (eastWord x n)) x := by
  intro i l
  by_cases a : i<8
  · exact common (r.ready _ _) e i a
  let j := (i-8).toNat
  have g : j<(eastWord x n).length := by rw [eastLength];unfold j;omega
  have f : i=8+↑j := by unfold j;omega
  rw [f,eastBit,dif_pos g]
  simp only [eastWord,List.getElem_ofFn]

def driftBit (east : Period) : Nat → Nat → Bool
  | 0,i => east.read i
  | t+1,i => localRule (driftBit east t i) (driftBit east t (i+1)) (driftBit east t (i+2))

theorem driftRepeats (east : Period) (t i : Nat) :
    driftBit east t (i+east.bits.length)=driftBit east t i := by
  induction t generalizing i with
  | zero => simp [driftBit,Period.read]
  | succ t ih =>
    rw [driftBit,driftBit,show i+east.bits.length+1=i+1+east.bits.length by omega,
      show i+east.bits.length+2=i+2+east.bits.length by omega,ih,ih,ih]

def driftTail (east : Period) (t : Nat) : Period where
  bits := List.ofFn (fun i : Fin east.bits.length => driftBit east t i.val)
  positive := by rw [List.length_ofFn];exact east.positive

theorem driftRead (east : Period) (t i : Nat) : (driftTail east t).read i=driftBit east t i := by
  have a (n k : Nat) : driftBit east t (k+east.bits.length*n)=driftBit east t k := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,driftRepeats,ih]
  have f := a (i/east.bits.length) (i%east.bits.length)
  rw [Nat.add_comm,Nat.div_add_mod] at f
  simp only [Period.read,driftTail,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  exact f.symm

/-- The all-zero period is unchanged, so a blank eastern background
allows every checkpoint to use precisely the original encoding. -/
theorem driftBlank (t : Nat) :
    driftTail ⟨[false],by decide⟩ t=⟨[false],by decide⟩ := by
  have b (i : Nat) : driftBit ⟨[false],by decide⟩ t i=false := by
    induction t generalizing i with
    | zero => simp [driftBit,Period.read]
    | succ t ih =>
      rw [driftBit,ih,ih,ih]
      rfl
  have same (x y : Period) (h : x.bits=y.bits) : x=y := by
    cases x;cases y;cases h;rfl
  apply same
  change [driftBit ⟨[false],by decide⟩ t 0]=[false]
  rw [b]

theorem ahead (p : Program) (d : Nat) (east : Period) (w : List Bool) (t i : Nat) :
    run ((input p d east).row w) t (8+↑(w.length+t+i))=driftBit east t i := by
  induction t generalizing i with
  | zero =>
    rw [run,Nat.add_zero,eastBit,dif_neg (by omega),Nat.add_sub_cancel_left,driftBit]
  | succ t ih =>
    rw [run,step,driftBit,show (8:Int)+↑(w.length+(t+1)+i)-1=8+↑(w.length+t+i) by omega,
      show (8:Int)+↑(w.length+(t+1)+i)+1=8+↑(w.length+t+(i+2)) by omega,
      show (8:Int)+↑(w.length+(t+1)+i)=8+↑(w.length+t+(i+1)) by omega,ih,ih,ih]

theorem reinstall (r : Repeats p d) {east : Period} {w : List Bool} {t : Nat}
    (e : Fits (run ((input p d east).row w) t) p) :
    let y := run ((input p d east).row w) t
    (input p d (driftTail east t)).row (eastWord y (w.length+t))=y := by
  funext i
  by_cases l : i<↑(w.length+t+8)
  · exact splice r e _ _ i l
  let k := (i-8).toNat
  rw [show i=8+↑k by unfold k;omega,eastBit,dif_neg (by rw [eastLength];unfold k;omega),
    eastLength,driftRead,←ahead p d east w,Nat.add_sub_of_le (by unfold k;omega)]

namespace Nine
open Triad (Token beginAt)
variable {Q : Type} {c : Code (Token Q)} {u : Sender Q} {s : Two.Config Q}

def readFrame (c : Code (Token Q)) (p : Program) (east : Period) (d : Nat) (w : List Bool) :=
  Eye.record c.address (receive p ((input p c.period east).row w)) 0 d

theorem Loaded.decode (h : Loaded c u s x d) (east : Period) :
    readFrame c u.program east d (eastWord x (length*d))=beginAt s := by
  apply Eq.trans _ h.2
  apply Code.record_eq
  intro i l
  cases i with
  | zero => simp [receive,contacts]
  | succ i =>
    have b := splice h.1.periodic h.1.ready east (length*d)
    rw [receive,receive,timestamp _ _ (by omega),timestamp _ _ (by omega),
      b.later _ (by unfold length at *;omega)]

theorem Format.finite (a : Format c u) (east : Period) (w : List Bool)
    (l : c.Line (beginAt u.s) (receive u.program ((input u.program c.period east).row w))
      (voice ((input u.program c.period east).row w))) (m : Nat) :
    ∃j,m+c.period*(beginAt u.s).length≤j ∧
      let y := scene ((input u.program c.period east).row w) j
      (input u.program c.period (driftTail east (length*j))).row
        (eastWord y (w.length+length*j))=y ∧
      Loaded c u (iterateSource (Two.step u.p) u.s m) y (c.period+8*j) := by
  obtain ⟨j,b,h⟩ := a.returns (a.periodic.ready _ _) l m
  exact ⟨j,b,reinstall a.periodic h.1.ready,h⟩

end Nine
end Rule30.Penta.Toll.Swift
