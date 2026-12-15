import Rule30.CompassQueueFlareNorVerdict
import Rule30.CompassQueueFlareWidth

/-! Two adjacent launches with different second tape symbols differ
at exactly one physical cell at promotion. A one-cell diagnostic
there exchanges the entire futures of the ordinary trajectories. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nor
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

theorem payload (b : Bool) (w : Word) :
    upper (true::b::w)=if b then 0x57b1 else 0x57b0 := by
  rw [cropped,show (true::b::w).take 2=[true,b] from rfl]
  cases b <;> decide +kernel

theorem transition (n : Nat) (b : Bool) (w : Word) :
    let c := clock n (true::b::w)
    let x := board n (true::b::w)
    run x 1 (c.tap 4+1)=b ∧ run x 2 (c.tap 4+2)=(!b) ∧
    (c.Mark 4 1 (c.row 1) ↔ c.row 1 (c.tap 4)=false) := by
  have h := high n (true::b::w)
  have a := h.run 1 0
  have s := h.run 2 0
  rw [frame,payload,Int.natCast_zero,Int.add_zero] at a s
  have m := (promoted n (b::w)).2.2.2
  dsimp only
  rw [m,tap]
  change _ ∧ _ ∧ (some b=some true ↔ run (board n (true::b::w)) 2 (site n+18+↑(2:Nat))=false)
  rw [show site n+18+1=site n+18+↑(1:Nat) by omega,
    show site n+18+2=site n+18+↑(2:Nat) by omega,a,s]
  cases b <;> decide +kernel

theorem exchange (n : Nat) (b : Bool) (u v : Word) :
    Copy.flip (run (board n (true::b::u)) 2) (site n+20)=
      run (board n (true::(!b)::v)) 2 := by
  have p := (rest n (true::b::u)).ready.armed
  have q := (rest n (true::(!b)::v)).ready.armed
  have c : Rounds.walk (fuel (true::b::u)) 2 ^^^ 2^20=Rounds.walk (fuel (true::(!b)::v)) 2 := by
    rw [fuel,fuel,payload,payload]
    cases b <;> decide +kernel
  funext i
  rw [Copy.flip]
  by_cases g : i<site n
  · rw [if_neg (by omega),(p.prefix 2 (by decide)).1 _ g,(q.prefix 2 (by decide)).1 _ g]
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=site n+↑k := ⟨(i-site n).toNat,by omega⟩
  rw [Rounds.path p (Rounds.initial n _) (by decide : 2≤11) k,
    Rounds.path q (Rounds.initial n _) (by decide : 2≤11) k,←c,Nat.testBit_xor,
    Nat.testBit_two_pow]
  split
  · rw [decide_eq_true (by omega),Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

theorem later {x : Row} {t u : Nat} (h : first x (t+u)) : first (run x t) u :=
  ⟨by rw [←run_add];exact h.1,fun i hi => by rw [←run_add];exact h.2 _ (by omega)⟩

theorem unheard {x : Row} (h : ¬rings x) (t : Nat) : ¬rings (run x t) :=
  fun ⟨i,v⟩ => h ⟨t+i,by rw [run_add];exact v⟩

theorem contrast (n : Nat) (u v : Word) :
    let x := run (board n (true::true::u)) 2
    let y := run (board n (true::false::v)) 2
    first x (126+26*n) ∧ ¬rings y ∧
    ¬rings (Copy.flip x (site n+20)) ∧ first (Copy.flip y (site n+20)) (126+26*n) := by
  have a : first (run (board n (true::true::u)) 2) (126+26*n) := by
    apply later
    rw [show 2+(126+26*n)=128+26*n by omega]
    exact sent _ rfl
  have e : ¬rings (run (board n (true::false::v)) 2) :=
    unheard (silent _ (by simp [Success])) _
  dsimp only
  rw [exchange n true u v,exchange n false v u]
  exact ⟨a,e,e,a⟩

theorem exposed (n m : Nat) (b : Bool) :
    let c := clock n (after m b)
    let x := board n (after m b)
    c.tap 4=site n+18 ∧
    run x 1 (site n+19)=b ∧ run x 2 (site n+20)=(!b) ∧
    (c.Mark 4 1 (c.row 1) ↔ b=true) ∧
    (rings x ↔ b=true) := by
  have p (b : Bool) (v : Word) :
      let c := clock n (true::b::v)
      let x := board n (true::b::v)
      c.tap 4=site n+18 ∧
      run x 1 (site n+19)=b ∧ run x 2 (site n+20)=(!b) ∧
      (c.Mark 4 1 (c.row 1) ↔ b=true) ∧ (rings x ↔ b=true) := by
    have g := transition n b v
    dsimp only at g ⊢
    rw [tap,show site n+18+1=site n+19 by omega,show site n+18+2=site n+20 by omega] at g
    rw [detected]
    have r := (promoted n (b::v)).2.2.2.trans (show (b::v).head?=some true ↔ b=true by simp)
    exact ⟨tap ..,g.1,g.2.1,r,r⟩
  cases b
  · exact p false (true::false::true::written m)
  exact p true (written (m+1))

theorem swapped (n m : Nat) (b : Bool) :
    Copy.flip (run (board n (after m b)) 2) (site n+20)=
      run (board n (after m (!b))) 2 := by
  cases b
  · exact exchange n false (true::false::true::written m) (written (m+1))
  exact exchange n true (written (m+1)) (true::false::true::written m)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Nor
