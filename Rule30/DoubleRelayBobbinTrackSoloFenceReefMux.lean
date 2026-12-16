import Rule30.DoubleRelayBobbinTrackSoloFenceReefPort
import Rule30.Packet

/-! Three adjacent arbitrary bits form a multiplexer. Its four-tick voltage is exposed and its complement becomes the selector of the next multiplexer on the same stock. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

open Packet
open Plan.Packed (pack pack_lt pack_bit join)

/-- Only the strict west of the first input is initialized. -/
def Base (x : Row) (d : Int) := ∀i<d,x i=stock (i-d+2)

def gate (a b c : Bool) := if b then a else c
def result (x : Row) (d : Int) := gate (x d) (x (d+1)) (x (d+2))

structure Copy (x : Row) (d : Int) (v : Bool) : Prop where
  ready : Base x d
  left : x d=false
  selector : x (d+1)=!v
  right : x (d+2)=true

variable {x : Row} {d : Int} {v : Bool}

theorem Copy.value (h : Copy x d v) : result x d=v := by
  rw [result,h.left,h.selector,h.right]
  cases v <;> rfl

theorem Base.far (h : Base x d) {i : Int} {t : Nat} (k : i+↑t<d) :
    run x t i=stock (i-d+2+3*↑t) := by
  induction t generalizing i with
  | zero => simpa [run] using h i (by omega)
  | succ t ih =>
    rw [run,step,ih (by omega),ih (by omega),ih (by omega),
      show i-1-d+2+3*↑t=i-d+2+3*↑t-1 by omega,
      show i+1-d+2+3*↑t=i-d+2+3*↑t+1 by omega,rule]
    congr 1
    omega

private def inp (a : Nat) := join 1 15 0x4796 a
private def fn (a : Nat) := gate (a.testBit 0) (a.testBit 1) (a.testBit 2)
private def four (b : Bool) : Nat := if b then 0xbcb else 0x3cb
private def six (b : Bool) : Nat := if b then 0x123 else 0x1a3

private theorem table4 : ∀a : Fin 64,agree 12 (evolve (inp a.val) 4)
    (four (fn a.val))=true := by decide +kernel

private theorem table6 : ∀a : Fin 64,agree 9 (evolve (inp a.val) 6)
    (six (fn a.val))=true := by decide +kernel

private theorem packet (h : Base x d) :
    ∃a : Fin 64,Has x (d-15) 21 (inp a.val) ∧ fn a.val=result x d := by
  let y := fun i : Nat => x (d+i)
  have a : Has x (d-15) 15 0x4796 := by
    intro i l
    rw [h _ (by omega),show d-15+↑i-d+2=(i:Int)-13 by omega]
    exact (show ∀j : Fin 15,(0x4796:Nat).testBit j.val=stock (↑j.val-13)
      by decide +kernel) ⟨i,l⟩
  have b : Has x (d-15+↑(15:Nat)) 6 (pack y 6) := by
    intro i l
    rw [show d-15+↑(15:Nat)=d by omega,pack_bit,decide_eq_true l,Bool.true_and]
  refine ⟨⟨pack y 6,pack_lt y _⟩,a.append b,?_⟩
  simp only [fn,result,pack_bit]
  simp [y]

private theorem image (h : Base x d) :
    Has (run x 4) (d-11) 12 (four (result x d)) ∧
    Has (run x 6) (d-9) 9 (six (result x d)) := by
  obtain ⟨a,p,f⟩ := packet h
  rw [←f,show d-11=d-15+↑(4:Nat) by omega,show d-9=d-15+↑(6:Nat) by omega]
  exact ⟨(p.after (m:=12) 4 (by decide)).replace (by decide) (table4 a),
      (p.after (m:=9) 6 (by decide)).replace (by decide) (table6 a)⟩

theorem Base.output (h : Base x d) : run x 4 d=result x d := by
  have p := (image h).1 11 (by decide)
  rw [show d-11+↑(11:Nat)=d by omega] at p
  rw [←p]
  cases result x d <;> decide

theorem Base.aperture (h : Base x d) {i : Int} (e : i<d) :
    run x 4 i=stock (i-d+14) := by
  by_cases z : i<d-11
  · rw [h.far (by omega),show i-d+2+3*↑(4:Nat)=i-d+14 by omega]
  have g : ∀(b : Bool)(j : Fin 11), (four b).testBit j.val=stock (↑j.val+3) :=
    by decide +kernel
  have f := (image h).1 (i-d+11).toNat (by omega)
  rw [show d-11+↑(i-d+11).toNat=i by omega] at f
  rw [←f,show i-d+14=(↑(i-d+11).toNat:Int)+3 by omega]
  exact g _ ⟨(i-d+11).toNat,by omega⟩

theorem Base.returning (h : Base x d) : Copy (run x 6) (d-3) (result x d) := by
  have f := (image h).2
  constructor
  · intro i e
    by_cases z : i<d-9
    · rw [h.far (by omega)]
      exact cycle (by omega)
    have g : ∀(b : Bool)(j : Fin 6),(six b).testBit j.val=stock (↑j.val-4) :=
      by decide +kernel
    have k := f (i-d+9).toNat (by omega)
    rw [show d-9+↑(i-d+9).toNat=i by omega] at k
    rw [←k,show i-(d-3)+2=(↑(i-d+9).toNat:Int)-4 by omega]
    exact g _ ⟨(i-d+9).toNat,by omega⟩
  · rw [show d-3=d-9+↑(6:Nat) by omega,←f 6 (by decide)]
    cases result x d <;> decide
  · rw [show d-3+1=d-9+↑(7:Nat) by omega,←f 7 (by decide)]
    cases result x d <;> decide
  rw [show d-3+2=d-9+↑(8:Nat) by omega,←f 8 (by decide)]
  cases result x d <;> decide

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
