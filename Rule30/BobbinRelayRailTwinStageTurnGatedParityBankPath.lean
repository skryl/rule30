import Rule30.BobbinRelayRailTwinStageTurnGatedParityBankMargin

/-!
The same passive 14-cell reader still stops on its first packet from the same starting position, even with the new bank farther west.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

set_option maxHeartbeats 2000000
def cursor (y : Row) := Head.follow y (-951)
def endAt (r : Nat) := start r+28

variable {N i j t : Nat} {c : Bool}

theorem close (u : i≤N) (v : j≤N) (c : Bool) (e : t≤endAt (pulses N i j)) :
    ↑t-1015≤cursor (Recovery.initial N i j c) t :=
  near (margin u v c e) (Head.tracks (Head.beginTwo (Recovery.ready u v c)) t)

theorem window (u : i≤N) (v : j≤N) (c : Bool) (e : t≤endAt (pulses N i j))
    (d : Nat) (l : d≤14) :
    ∀r : Nat,Rule30.run (initial N i j c) (t+d) (cursor (Recovery.initial N i j c) t+↑r)=
      Rule30.run (Recovery.initial N i j c) (t+d) (cursor (Recovery.initial N i j c) t+↑r) := by
  intro r
  have h := close u v c e
  exact right _ _ _ _ _ _ (by omega)

def Copies (x y : Row) (T : Nat) :=
  ∀t≤T,∀i : Nat,i<14 →
    Rule30.run x t (cursor y t+↑i)=Rule30.run y t (cursor y t+↑i)

variable {x y : Row} {T : Nat} {b f : Bool}

theorem same (h : Copies x y T) (e : t≤T) : cursor x t=cursor y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have l : t≤T := by omega
    have d := Head.localRead (h t l) false false
    change cursor x t+↑(Head.move (Rule30.run x t) (cursor x t))=
      cursor y t+↑(Head.move (Rule30.run y t) (cursor y t))
    rw [ih l,d.2]

theorem sense (h : Copies x y T) (e : t≤T) (b f : Bool) :
    Head.sense x (-951) t b f=Head.sense y (-951) t b f := by
  change Head.reads (Rule30.run x t) (cursor x t) b f=_
  rw [same h e]
  exact (Head.localRead (h t e) b f).1

theorem transferred {z : Int} (h : Copies x y T)
    (k : Head.Front y (-951) T b f ∧ cursor y T=z) :
    Head.Front x (-951) T b f ∧ cursor x T=z := by
  obtain ⟨⟨p,r,w⟩,a⟩ := k
  have l := Nat.le_refl T
  refine ⟨⟨(sense h l _ _).trans p,?_,?_⟩,(same h l).trans a⟩
  · intro t d m n
    exact (sense h (Nat.le_of_lt d) m n).trans (r t d m n)
  intro m n g
  exact w m n ((sense h l m n).symm.trans g)

theorem copies (u : i≤N) (v : j≤N) (c : Bool) :
    Copies (initial N i j c) (Recovery.initial N i j c) (endAt (pulses N i j)) :=
  fun _ e r _ => window u v c e 0 (by decide) r

theorem unscheduled (u : i≤N) (v : j≤N) (c : Bool) :
    let r := pulses N i j
    Head.Front (initial N i j c) (-951) (endAt r) (odd r) c ∧
    cursor (initial N i j c) (endAt r)=site (endAt r) (Head.front (odd r)) := by
  have s := Head.observes (Head.beginTwo (Recovery.ready u v c)) (Head.two u v c)
  exact transferred (copies u v c) s

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank
