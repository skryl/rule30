import Rule30.TwoFeedbackPad

/-!
The final delimiter must preserve the live bit. Use the inverter once
more, followed by the ordinary clock. In an active X-positive, h-zero
run it would instead be followed by another inverter. Bit −763 of the
launch row distinguishes exactly these two cases by left permutivity.
-/
namespace Rule30.Two.Feedback.Full
open Recurrent Recurrent.Line Wall Routing Routing.Op Plan.Packed Packet

private theorem load_iff {o : Op} (a : o.Safe) (x y : Row) (n : Nat) :
    Pins (o.load x) (o.width+n) (o.load y) ↔ Pins x n y := by
  refine ⟨?_,preserve a⟩
  intro h j l u
  let z : Row := fun i => if i<0 then o.load x i else o.load y i
  have p := Op.ready a x
  have q := Op.ready a y
  rw [← p.2 j u,← q.2 j u,shield a p.1 (y:=z) (fun _ hi => (if_pos hi).symm) j u]
  unfold Op.turn
  apply light_cone
  intro i lo _
  unfold z
  split
  · exact h i (by omega) (by assumption)
  · rfl

private theorem clock_iff (x y : Row) (k n : Nat) :
    Pins (Line.clock k x) (19*k+n) (Line.clock k y) ↔ Pins x n y := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.zero_add];rfl
  | succ k ih =>
    rw [Line.clock,Line.clock,show 19*(k+1)+n=command.width+(19*k+n) by
      change _=19+(19*k+n);omega,load_iff safe,ih]

private theorem cmd_iff (q : Instruction) (x y : Row) (n : Nat) :
    Pins (Line.control q x) (760+n) (Line.control q y) ↔ Pins x n y := by
  rw [Line.control,Line.control,show 760+n=(op q).width+(19*39+n) by
    change _=19+(19*39+n);omega,load_iff (op_safe q),clock_iff]

private def sample := join 1 717 (prior 41 >>> 16) 0x2ef27b8a50e1
private def reference : Row := fun i => sample.testBit (i+763).toNat

private theorem calibration : Line.control (code true) ground (-763)=true := by
  have cmd : (op (code true)).Present reference := by
    have h : ∀ j : Fin 19, (opcode (code true)).testBit j.val=sample.testBit (744+j.val) := by
      decide +kernel
    intro i l
    change (opcode (code true)).testBit i=sample.testBit (-19+(i:Int)+763).toNat
    rw [show (-19+(i:Int)+763).toNat=744+i by omega]
    exact h ⟨i,l⟩
  have v : Has reference (-763) 770 sample := by
    intro i _
    rw [reference,show (-763+(i:Int)+763).toNat=i by omega]
  have t : Has (run reference 13) (-750) 744 (prior 40 >>> 16) :=
    (v.after (m:=744) 13 (by decide)).replace (by decide) (by decide +kernel)
  have b : Has ground (-760) 760 (prior 40) := before (x:=ground) (fun _ _ => rfl) 40 (by decide)
  have g := Op.ready (op_safe (code true)) (Line.clock 39 ground)
  have p : Pins (Line.control (code true) ground) 763 reference := by
    apply recover (n:=744) (op_safe (code true)) g.1 cmd
    intro i l u
    rw [g.2 i u,← fixed_clock 39 i u]
    have f := t (i+744).toNat (by omega)
    rw [Nat.testBit_shiftRight,b _ (by omega),show -760+↑(16+(i+744).toNat)=i by omega,
      show -750+↑(i+744).toNat=i+13-19 by omega] at f
    exact f
  rw [p _ (by decide) (by decide)]
  exact (by decide +kernel : reference (-763)=true)

private theorem extend {x y : Row} {n : Nat} (a : Pins x n y) :
    Pins x (n+1) y ↔ x (-↑(n+1:Nat))=y (-↑(n+1:Nat)) := by
  refine ⟨fun h => h _ (by omega) (by omega),?_⟩
  intro e i l u
  by_cases h : i= -↑(n+1:Nat)
  · subst i;exact e
  exact a _ (by omega) u

theorem marker {r y : Row} (a : LeftEq r (Line.control (code true) y))
    (v : y (-1)=true) (w : y (-2)=false) : r (-763)=(!y (-3)) := by
  have g : ground (-1)=true ∧ ground (-2)=false ∧ ground (-3)=false := by decide +kernel
  have f : Pins y 2 ground := by
    intro i lo hi
    rcases show i= -2 ∨ i= -1 by omega with rfl|rfl
    · exact w.trans g.2.1.symm
    · exact v.trans g.1.symm
  have h := cmd_iff (code true) y ground 3
  have k := extend (Pad.preserve_control f (code true))
  change Pins _ 763 _ ↔ Line.control (code true) y (-763)=Line.control (code true) ground (-763) at k
  have p := k.symm.trans (h.trans (extend f))
  change _ ↔ y (-3)=ground (-3) at p
  rw [calibration,g.2.2] at p
  rw [a _ (by decide)]
  exact Bool.eq_iff_iff.mpr (by simpa using p)

def endWord : Nat → Pad.Letters
  | 0 => [code true]
  | h+1 => (false,false)::endWord h

def letters : Nat → Nat → Pad.Letters
  | 0,h => endWord h
  | x+1,h => code (decide (h=0))::letters x (h-1)

theorem size (x h : Nat) : (letters x h).length=max x h+1 := by
  induction x generalizing h with
  | zero =>
    rw [letters]
    induction h with
    | zero => rfl
    | succ h ih => rw [endWord,List.length_cons,ih];omega
  | succ x ih => rw [letters,List.length_cons,ih];omega

def line (x h d : Nat) := Pad.tape (letters x h) d

def xZero (r : Row) := !r (-1) || (r (-13) && r (-763))

private theorem head {r y : Row} {q : Instruction} (a : LeftEq r (Line.control q y)) :
    Has r (-19) 19 (opcode q) := (readied (op_safe q) a).1

private theorem delimiter (x d : Nat) (u : 0<d) :
    xZero (line x 0 d)=decide (x=0) ∧ line x 0 d (-13)=true := by
  let y := match x with
    | 0 => Line.clock d stripe
    | k+1 => line k 0 d
  have e : line x 0 d=Line.control (code true) y := by cases x <;> rfl
  have p : y (-1)=true ∧ y (-2)=false ∧ y (-3)=decide (x≠0) := by
    unfold y
    cases x with
    | zero =>
      have g := command_word d stripe
      exact ⟨g _ (by omega) (by decide),g _ (by omega) (by decide),g _ (by omega) (by decide)⟩
    | succ x =>
      have h : ∃ y, line x 0 d=Line.control (code true) y := by
        cases x with
        | zero => exact ⟨Line.clock d stripe,rfl⟩
        | succ x => exact ⟨line x 0 d,rfl⟩
      obtain ⟨v,g⟩ := h
      change line x 0 d (-1)=true ∧ line x 0 d (-2)=false ∧ line x 0 d (-3)=decide (x+1≠0)
      rw [g]
      have f := head (r:=Line.control (code true) v) (q:=code true) (y:=v) (fun _ _ => rfl)
      rw [decide_eq_true (show x+1≠0 by omega)]
      exact ⟨(f 18 (by decide)).symm,(f 17 (by decide)).symm,(f 16 (by decide)).symm⟩
  have a : LeftEq (line x 0 d) (Line.control (code true) y) := fun _ _ => by rw [e]
  have g := head a
  have i : line x 0 d (-1)=true := (g 18 (by decide)).symm
  have j : line x 0 d (-13)=true := (g 6 (by decide)).symm
  rw [xZero,i,j,marker a p.1 p.2.1,p.2.2]
  simp

theorem unary {r : Row} {x h d : Nat} (a : LeftEq r (line x h d)) (u : 0<d) :
    xZero r=decide (x=0) ∧ r (-13)=decide (h=0) := by
  rw [xZero,a _ (by decide),a _ (by decide),a _ (by decide)]
  cases h with
  | zero => exact delimiter x d u
  | succ h =>
    cases x with
    | zero =>
      have f := head (r:=line 0 (h+1) d) (q:=(false,false))
        (y:=line 0 h d) (fun _ _ => rfl)
      have i : line 0 (h+1) d (-1)=false := (f 18 (by decide)).symm
      have j : line 0 (h+1) d (-13)=false := (f 6 (by decide)).symm
      simp [i,j]
    | succ x =>
      have f := head (r:=line (x+1) (h+1) d) (q:=code false)
        (y:=line x h d) (fun _ _ => rfl)
      have i : line (x+1) (h+1) d (-1)=true := (f 18 (by decide)).symm
      have j : line (x+1) (h+1) d (-13)=false := (f 6 (by decide)).symm
      simp [i,j]

end Rule30.Two.Feedback.Full
