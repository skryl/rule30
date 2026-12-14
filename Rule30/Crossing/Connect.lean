import Rule30.Crossing.Strip

/-!
The selected low output becomes the active selector of a second
crossing, without changing any cells between instructions. A
diagnostic edit of that output prevents the second activation.
-/
namespace Rule30.PhaseReader.Memory.Route.Connect
open MovingCounter Packet Plan.Packed Routing Strip

def loader : Op := ⟨11,95,0x25e76c50ec50ec50ec50ec03,0⟩
def scan : Op := ⟨52,78,0x1ddddddddddddddddd9d,0⟩
def link : Op := ⟨26,40,0x3c988b6b69,0⟩

def size (s : Bool) := if s then 29 else 5
def word (s off : Bool) : Nat :=
  if s then (if off then 0x17777777 else 0x16777777) else (if off then 23 else 22)
def Header (x : Row) (s : Bool) (off := false) := Has x 0 (size s) (word s off)

def delay (s : Bool) := 16*s.toNat
def chosen (x : Row) (s : Bool) := front (scan.turn x) (delay s)
def finish (x : Row) := link.turn (scan.turn x)
def changed (x : Row) (s : Bool) :=
  atSite (front (edit (chosen x s) 0 (!s)) (26-delay s)) (-40)

variable {x y : Row} {s : Bool}
private def cutLoad : List Bool := [true, false, true, true, false]
private def cutScan : List Bool := [
    true, false, true, false, true, false, true, false, true, false,
    true, false, true, false, true, false, true, false, true, true,
    true, true, true, false]
private def early : List Bool := [
    true, false, true, true, true, true, false, true, true, true,
    true, true, false, true, true, true, true, true, false, true]
private def earlyOff : List Bool := [
    true, false, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true]
private def beforeLate : List Bool := [
    true, false, true, true, true, true, false, true, true, true,
    true, true, false, true, true, true, true, true, false, true]
private def lateOff : List Bool := [
    true, false, true, false, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true,
    true, true, true, true]
private def cutLink : List Bool := [false, true, true, true, true, true, true, true, true, false]
private def takeEarly : List Bool := [true, false, true, false, true, true, true, true, true, true]
private def takeEarlyOff : List Bool := [true, true, true, true, true, true, true, false, false, true]
private def takeLate : List Bool := [true, true, true, true, false, true]
private def sendLate : List Bool := [true, false, true, true]
private def sendLateOff : List Bool := [true, false, true, true]

theorem safeLoader : Protected loader :=
  protects (bs:=cutLoad) (by decide) (by decide +kernel)

theorem safeScan : Protected scan :=
  protects (bs:=cutScan) (by decide) (by decide +kernel)

theorem safeLink : Protected link :=
  protects (bs:=cutLink) (by decide) (by decide +kernel)

theorem turn_eq (x : Row) (o : Op) :
    o.turn x = atSite (front x o.ticks) (-o.width) := by
  funext i
  rw [Op.turn,atSite,front]
  congr 1
  omega

theorem local_eq (x : Row) (j : Int) (t : Nat) :
    front (atSite x j) t = atSite (front x t) j := by
  funext i
  rw [front,shift,atSite,front,Int.add_assoc]

theorem chosen_eq (x : Row) (s : Bool) :
    chosen x s = atSite (front x (52+delay s)) (-78) := by
  rw [chosen,turn_eq,local_eq,← combine]
  rfl

theorem finish_eq (x : Row) (s : Bool) :
    finish x = atSite (front (chosen x s) (26-delay s)) (-40) := by
  rw [finish,turn_eq,chosen,← combine,show delay s+(26-delay s)=26 by cases s <;> decide]
  rfl

private theorem zeroDelay (x : Row) : chosen x false = scan.turn x := by
  funext i
  simp [chosen,delay,front,run]

private theorem before_late (cmd : scan.Present x) (h : Header x true) :
    Has (scan.turn x) 0 29 0x6777727 := by
  rw [turn_eq]
  exact moved cmd h (bs:=beforeLate) (by decide) (by decide +kernel)

/-- The activated packet is also the selected receiver's output,
with low cell s. -/
theorem present (cmd : scan.Present x) (h : Header x s)
    (l : link.Present (scan.turn x)) :
    Has (chosen x s) 0 5 (22+s.toNat) ∧
      (s = true → Has (chosen x s) (-40) 40 0x0f35b24db2) := by
  cases s with
  | false =>
    rw [zeroDelay,turn_eq]
    exact ⟨moved cmd h (bs:=early) (by decide) (by decide +kernel),by intro eq; cases eq⟩
  | true =>
    have z := moved (w:=45) (z:=0x170f35b24db2) l (before_late cmd h)
      (bs:=takeLate) (t:=16) (by decide) (by decide +kernel)
    have p : Has (chosen x true) (-40) (40+5) (join 1 40 0x0f35b24db2 23) := by
      intro i hi
      rw [show join 1 40 0x0f35b24db2 23=0x170f35b24db2 by decide,z _ hi,atSite,Int.zero_add]
      rfl
    have e := p.split
    rw [show -(40:Int)+↑(40:Nat)=0 by decide] at e
    exact ⟨e.2,fun _ => e.1⟩

theorem value (cmd : scan.Present x) (h : Header x s)
    (l : link.Present (scan.turn x)) : chosen x s 0 = s := by
  have e := (present cmd h l).1 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at e
  exact e.symm.trans (by cases s <;> decide)

/-- When the active marker has been switched off, the prescribed read
of this crossing gives the complement of the ordinary result. -/
theorem inactive (cmd : scan.Present x) (h : Header x s true) : chosen x s 0 = !s := by
  rw [chosen_eq]
  cases s with
  | false =>
    exact (moved (w:=1) (z:=1) cmd h (bs:=earlyOff) (t:=52)
      (by decide) (by decide +kernel) 0 (by decide)).symm
  | true =>
    exact (moved (w:=1) (z:=0) cmd h (bs:=lateOff) (t:=68)
      (by decide) (by decide +kernel) 0 (by decide)).symm

private theorem alter (h : Has x 0 5 (22+s.toNat)) :
    Has (edit x 0 (!s)) 0 5 (22+(!s).toNat) := by
  have tab : ∀ b : Bool, ∀ i : Fin 5,
      (22+(!b).toNat).testBit i.val =
        if i.val = 0 then !b else (22+b.toNat).testBit i.val := by decide +kernel
  intro i hi
  rw [tab s ⟨i,hi⟩]
  change (if i=0 then !s else (22+s.toNat).testBit i) = _
  rw [h i hi]
  simp [edit,show ((i:Int)=0) = (i=0) by apply propext;omega]

theorem renewed (cmd : scan.Present x) (h : Header x s)
    (l : link.Present (scan.turn x)) :
    Header (finish x) s ∧ Header (changed x s) s true := by
  obtain ⟨p,q⟩ := present cmd h l
  rw [finish_eq x s,changed]
  cases s with
  | false =>
    rw [zeroDelay] at p ⊢
    rw [show 26-delay false=26 by decide,show -(40:Int) = -(link.width:Int) by decide]
    exact ⟨moved (w:=5) (z:=22) (t:=26) l p (bs:=takeEarly) (by decide) (by decide +kernel),
      moved (w:=5) (z:=23) (t:=26) (x:=edit (scan.turn x) 0 true) (o:=link) (by
        intro i hi
        rw [l _ hi,edit,if_neg (by change -(40:Int)+i ≠ 0; change i<40 at hi; omega)])
        (alter (s:=false) p) (bs:=takeEarlyOff) (by decide) (by decide +kernel)⟩
  | true =>
    let o : Op := ⟨10,40,0x0f35b24db2,0⟩
    rw [show 26-delay true=10 by decide,show -(40:Int) = -(o.width:Int) by decide]
    have a : o.Present (chosen x true) := q rfl
    have b : o.Present (edit (chosen x true) 0 false) := by
      intro i hi
      rw [a _ hi,edit,if_neg (by change -(40:Int)+i ≠ 0; change i<40 at hi; omega)]
    exact ⟨moved (w:=29) (z:=0x16777777) (t:=10) a p (bs:=sendLate) (by decide) (by decide +kernel),
      moved (w:=29) (z:=0x17777777) (t:=10) b (alter (s:=true) p) (bs:=sendLateOff) (by decide) (by decide +kernel)⟩

/-- The diagnostic change to the selected bit does not disturb any
future program cells. -/
theorem intact (l : link.Present (scan.turn x)) (s : Bool) :
    Same (finish x) (changed x s) 0 := by
  cases s with
  | false =>
    rw [changed,zeroDelay]
    change Same (link.turn (scan.turn x))
      (atSite (front (edit (scan.turn x) 0 true) link.ticks) (-link.width)) 0
    rw [← turn_eq]
    apply safeLink l
    intro i hi
    rw [edit,if_neg (by omega)]
  | true =>
    intro i hi
    rw [finish_eq x true,changed,atSite,atSite,front,front]
    apply light_cone
    intro j _ le
    rw [edit,if_neg (by change j ≤ -40 + i + ↑(10:Nat) + ↑(10:Nat) at le; omega)]

end Rule30.PhaseReader.Memory.Route.Connect
