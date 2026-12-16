import Rule30.ForwardLoomTandemContact

/-! A local decoder for a vacancy, the literal 0001 and the
marked 11. The temporal double low itself needs no such decoder. -/
namespace Rule30.ForwardLoom.Tandem
open Seam Watched.Control

def packet (X : Row) :=
  if X 1 then flag X else if !X 2 && X 3 then returned X else []
def reply (b c : Bool) : Word :=
  if c then (if b then [true,true] else Seam.loop) else []

set_option maxRecDepth 8000 in
private theorem literal (s : Trial) (w : Word) :
    packet (result s w)=reply s.b s.c ∧
      (s.c=true → s.b=true → flag (result s w)=[true,true]) := by
  let x := answer s
  have g (j : Nat) (l : j<4) : result s w (1+↑j)=(x%16).testBit j := by
    rw [result,right,Watched.initial _ 4 j l]
  have a : result s w 1=(x%16).testBit 0 := g 0 (by decide)
  have b : result s w 2=(x%16).testBit 1 := g 1 (by decide)
  have c : result s w 3=(x%16).testBit 2 := g 2 (by decide)
  have d : result s w 4=(x%16).testBit 3 := g 3 (by decide)
  have z : result s w 0=false := rfl
  rw [packet,flag,returned,a,b,c,d,z]
  unfold x
  cases s <;> decide +kernel

theorem content (s : Trial) (w : Word) : packet (result s w)=reply s.b s.c :=
  (literal s w).1

theorem alert {s : Trial} (w : Word) (e : s.hit=true) :
    firstGap (result s w) 0 ∧ flag (result s w)=[true,true] := by
  rw [Trial.hit,Bool.and_eq_true] at e
  obtain ⟨a,b⟩ := e
  refine ⟨⟨⟨rfl,?_⟩,fun _ l => by omega⟩,(literal s w).2 b a⟩
  rw [(contactBits s w).2.2.2.2.2,a,b]
  rfl

end Rule30.ForwardLoom.Tandem
