import Rule30.FlareBobbinPrefixPath

/-! The first two Y records alone force a shield. Five X records alone force a catch, irrespective of the eastern continuation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Prefix

open ForwardLoom.Bobbin.Fifo (Digit Tape scan load letters)
open Pulse (Word)
open Center (word_bit)
open Center.Reverse (short crop)
set_option Elab.async false
variable {x : Row} {a : Int} {b : Bool} {i t j n : Nat}

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem slice (x : Row) (a : Int) (i j : Nat) :
    Center.Reverse.word x a (i+j)>>>i=Center.Reverse.word x (a+↑i) j := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_shiftRight]
  by_cases h : k<j
  · rw [word_bit _ _ (by omega),word_bit _ _ h]
    congr 1
    omega
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
      (Nat.pow_le_pow_right (by decide) (by omega))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
      (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem sealed :
    (states true 38).all (fun z => z%2^23==0x4b4841 && (shield 10).testBit (z>>>23))=true := by
  decide +kernel

theorem Preset.closed (h : Preset x (site n) true) :
    Rounds.Protected (run x 38) (n+2) 10 := by
  obtain ⟨b,g⟩ := h.path (i:=38) (by decide)
  have e := List.all_eq_true.mp sealed _ g
  rw [Bool.and_eq_true,beq_iff_eq] at e
  obtain ⟨u,v⟩ := e
  rw [Port.shrink _ _ _ 23 (by decide)] at u
  rw [show width true 38=23+9 by decide,slice] at v
  rw [Rounds.Protected,show gate (n+2)=site n+↑(23:Nat) by unfold gate site;omega]
  exact ⟨Resend.Rise.grow b u rfl (by decide) (by decide +kernel),v⟩

theorem Preset.silent (h : Preset x (site n) true) : ¬rings x := by
  rintro ⟨i,u⟩
  by_cases l : i<38
  · have b := (h.path (i:=i) (by change i≤38;omega)).1
    exact b.quiet (by unfold site;omega) (by unfold west site;omega) u
  have p := Rounds.persist h.closed (i-38)
  rw [←run_add,Nat.add_sub_of_le (by omega)] at p
  exact p.1.quiet (by unfold gate;omega) (by unfold gate;omega) u

private theorem missed : (states false 38).all (fun z => z.testBit 22)=true := by
  decide +kernel

private theorem caught :
    (states false 49).all (fun z => !(z.testBit 22) && !(z.testBit 23))=true := by
  decide +kernel

theorem Preset.double (h : Preset x (site n) false) :
    Port.firstDouble (run x 29) (site (n+1)) 1 := by
  have u := List.all_eq_true.mp missed _ (h.path (i:=38) (by decide)).2
  have g := List.all_eq_true.mp caught _ (h.path (i:=49) (by decide)).2
  rw [word_bit _ _ (by decide),show site n+↑(22:Nat)=site (n+1)+9 by unfold site;omega] at u
  rw [Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true',word_bit _ _ (by decide),
    word_bit _ _ (by decide),show site n+↑(22:Nat)=site (n+1)+9 by unfold site;omega,
    show site n+↑(23:Nat)=site (n+1)+10 by unfold site;omega] at g
  constructor
  · rw [Port.doubleLow,←run_add]
    exact g
  intro j l p
  rw [Port.doubleLow,←run_add,show j=0 by omega,show 29+(11*0+9)=38 by decide,u] at p
  exact Bool.false_ne_true p.1.symm

theorem Preset.spatial (h : Preset x (site n) false) : first x (106+26*n) := by
  have s := h.socket
  have v := (s.build.time (77+26*n)).mpr ⟨1,h.double,by omega⟩
  rw [show 106+26*n=29+(77+26*n) by omega]
  exact v.shift (fun i l => s.quiet (by omega))

theorem Preset.breaks (h : Preset x (site n) false) : Column.Heartbeat.breaks x (105+26*n) := by
  rw [Column.Heartbeat.first_miss h.socket.rest.ready.armed,show 105+26*n+1=106+26*n by omega]
  exact h.spatial

theorem decided (n : Nat) (u : Word) :
    Column.Heartbeat.intact (boardAt n true u) ∧
    Column.Heartbeat.breaks (boardAt n false u) (105+26*n) := by
  exact ⟨(Column.Heartbeat.exact_clock (ready n true u).socket.rest.ready.armed).mpr
    (ready n true u).silent,(ready n false u).breaks⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Prefix
