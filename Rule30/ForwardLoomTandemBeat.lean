import Rule30.ForwardLoomTandemCausal

/-! Every intervening odd tick is high, independently of both
inputs. The writer and the storage transfers share one clock. -/
namespace Rule30.ForwardLoom.Tandem
open Seam Watched.Control
open Rejoin (fits visit sweep)

structure Clock (X : Row) (n : Nat) (Y : Row) : Prop where
  eq : run X (2*n)=Y
  high : ∀j<n,beat X j=true

variable {X Y Z : Row} {n m : Nat} (g : Clock X n Y)
include g

theorem Clock.next (j : Nat) : beat X (n+j)=beat Y j := by
  rw [beat,Nat.mul_add,Nat.add_assoc,run_add,g.eq]
  rfl

theorem Clock.join (e : Clock Y m Z) : Clock X (n+m) Z := by
  refine ⟨by rw [Nat.mul_add,run_add,g.eq,e.eq],fun j l => ?_⟩
  by_cases h : j<n
  · exact g.high _ h
  rw [show j=n+(j-n) by omega,g.next]
  exact e.high _ (by omega)

theorem Clock.broken (e : Missing Y m) : Missing X (n+m) := by
  refine ⟨(g.next _).trans e.1,fun j l => ?_⟩
  by_cases h : j<n
  · exact g.high _ h
  rw [show j=n+(j-n) by omega,g.next]
  exact e.2 _ (by omega)

theorem Clock.stays (e : ∀j,beat Y j=true) (j : Nat) : beat X j=true := by
  by_cases h : j<n
  · exact g.high _ h
  rw [show j=n+(j-n) by omega,g.next,e]

omit g

theorem plan {z : Rejoin.Plan} {x : Nat} (h : fits z x=true) (p : Rail) :
    Clock (visit z p x) z.length (build p (sweep z x)) :=
  ⟨Rejoin.through h p,Rejoin.high h p⟩

theorem start (b c : Bool) (w : Word) :
    Clock (input b c w) 134 (visit front (first w) (stock b c)) := by
  refine ⟨(before _ _ _).eq,fun j l => ?_⟩
  let u := load b c
  let p := Recall.pre (Recall.wait 48) (rail w)
  have e : u.length=11 := rfl
  change run (Recall.writer u p) (2*j+1) 0=true
  by_cases g : j<110
  · exact Recall.beat (Recall.even _) (Recall.valid (prepare b c)) _ _
      (by rw [Recall.size,e];omega)
  rw [show 2*j+1=20*u.length+(2*j+1-20*u.length) by omega,run_add,
    (Recall.wrote (prepare b c) _).1.eq]
  exact Recall.sustain 48 _ (rail w) _ (by omega)

end Rule30.ForwardLoom.Tandem
