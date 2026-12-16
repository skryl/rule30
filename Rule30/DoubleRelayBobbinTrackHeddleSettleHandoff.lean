import Rule30.DoubleRelayBobbinTrackHeddleSettleDistant

/-! One intermediate physical site controls the first alarm. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Settle
open Packet
open Plan.Packed (join)
set_option Elab.async false
set_option maxRecDepth 50000

def signature (b : Bool) := ((if b then 0x997a else 0xea7a)/4)%4096

def meeting (east : Row) (b : Bool) := run (board east b) 847

theorem received (east : Row) (b : Bool) : Has (meeting east b) 2 12 (signature b) := by
  have c : ∀d : Bool, rounds (payload d) 77%2^12=signature d := by decide +kernel
  have q := throughRounds (ready east b) (launched 1035 (payload b) east).2 77 12 (by decide)
  intro i l
  rw [←c b,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,q _ l]
  rfl

theorem contact (east : Row) (b : Bool) :
    meeting east b 2=false ∧ meeting east b 4=true ∧ meeting east b 8=b := by
  have h := received east b
  have a := h 0 (by decide)
  have d := h 2 (by decide)
  have v := h 6 (by decide)
  cases b <;> exact ⟨a.symm,d.symm,v.symm⟩

private def adjusted (b u : Bool) := signature b%64 + 64*u.toNat + 128*(signature b/128)

/-- Replacing just the received signal can suppress or initiate the
next high, whichever value was generated at site eight. -/
theorem use (east : Row) (b u : Bool) :
    run (put (meeting east b) 8 u) 11 2= !u := by
  have r : Ready (meeting east b) := (ready east b).returning 77
  have v : Ready (put (meeting east b) 8 u) :=
    r.replace (fun i k => by rw [put,if_neg (by omega)])
  have a : ∀ b u : Bool, ∀ i : Fin 12,
      (adjusted b u).testBit i.val=(if i.val=6 then u else (signature b).testBit i.val) := by
    decide +kernel
  have p : Has (put (meeting east b) 8 u) 2 12 (adjusted b u) := by
    intro i l
    rw [a b u ⟨i,l⟩]
    dsimp only
    rw [received east b _ l,put]
    split <;> next h => simp [show (2+(↑i:Int)=8) ↔ i=6 by omega,h]
  have f : ∀ b u : Bool,(Link.next (adjusted b u)).testBit 0= !u := by decide +kernel
  have q := Link.advance v (n:=1) p 0 (by decide)
  rw [f] at q
  exact q.symm

private def slice (b : Bool) (k j : Nat) :=
  (evolve (join 1 11 0x468 (rounds (payload b) k)) j).testBit (11-j)

set_option maxHeartbeats 1000000 in
private theorem first : ∀b : Bool,∀k : Fin 8,∀j : Fin 11,
    slice b k.val j.val=Hold.out false j.val := by decide +kernel

theorem early (east : Row) (b : Bool) {k j : Nat} (l : k<8) (p : j<11) :
    run (board east b) (11*k+j) 2=Hold.out false j := by
  let z := run (board east b) (11*k)
  have h : Ready z := (ready east b).returning k
  have west : Has z (-9) 11 0x468 := by
    intro i a
    rw [h.west _ (by omega)]
    have f : ∀i : Fin 11,(0x468 : Nat).testBit i.val=
        install (fun _ => false) (-9+↑i.val) := by decide +kernel
    rw [f ⟨i,a⟩]
    simp [install,show (-9+↑i:Int)<2 by omega]
  have q : Has z (-9+↑(11:Nat)) 12 (rounds (payload b) k) :=
    throughRounds (ready east b) (launched 1035 (payload b) east).2 k 12 (by omega)
  have g := (west.append q).after (m:=23-2*j) j (by omega) (11-j) (by omega)
  rw [show (-9+(↑j:Int)+↑(11-j))=2 by omega] at g
  rw [run_add]
  exact g.symm.trans (first b ⟨k,l⟩ ⟨j,p⟩)

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Settle
