import Rule30.WatchHeadCanalSoloTripleData

/-! Stationary detector for every compatible mask. The selected
site may be the same for the entire library. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Triple
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll)
open Packet (agree)

theorem short (x : Row) (j : Int) : code x j<8 := by
  unfold code
  cases x j <;> cases x (j+1) <;> cases x (j+2) <;> decide

theorem triple (x : Row) (j : Int) : Has x j 3 (code x j) := by
  have f : ∀a b c : Bool,
      let u := a.toNat+2*b.toNat+4*c.toNat
      u.testBit 0=a ∧ u.testBit 1=b ∧ u.testBit 2=c := by decide +kernel
  obtain ⟨a,b,c⟩ := f (x j) (x (j+1)) (x (j+2))
  intro i l
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · simpa [code] using a
  · exact b
  exact c

variable {x : Row} {j : Int} {p : Bool} {m : Nat} {c : Circuit}

theorem response (ok : c.check p m=true) (h : Prefix x j c.width c.seed)
    (l : 137≤j) : Alarm x ↔ m.testBit (code x (j+↑c.width))=true := by
  simp only [Circuit.check,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ok
  have e : Prefix x j (c.width+3) (join 1 c.width c.seed (code x (j+↑c.width))) :=
    ⟨h.west,h.packet.append (triple x _)⟩
  have a := certify e l (ok.2 _ (short x _))
  cases v : m.testBit (code x (j+↑c.width)) <;> rw [v] at a
  · exact ⟨fun z => False.elim (Armed.quiet a z),fun z => Bool.noConfusion z⟩
  exact ⟨fun _ => rfl,fun _ => a⟩

def prepare (c : Circuit) (i : Int) : Row := fun u =>
  if u<i-↑c.width then Steer.wall (i-↑c.width) u else c.seed.testBit (u-(i-↑c.width)).toNat

theorem predecessor (ok : c.check p m=true) (i : Int) : prepare c i (i-1)=p := by
  simp only [Circuit.check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  rw [prepare,if_neg (by omega),show (i-1-(i-↑c.width)).toNat=c.width-1 by omega]
  exact ok.1.2

theorem builds (ok : c.check p m=true) (i : Int) (l : 205≤i) :
    Computes (prepare c i) i m Alarm := by
  have z := ok
  simp only [Circuit.check,Bool.and_eq_true,decide_eq_true_eq] at z
  intro y g
  have a : Prefix y (i-↑c.width) c.width c.seed := by
    refine ⟨?_,?_⟩
    · intro k u
      rw [g k (by omega),prepare,if_pos u]
    intro k u
    rw [g _ (by omega),prepare,if_neg (by omega),
      show (i-↑c.width+↑k-(i-↑c.width)).toNat=k by omega]
  have d := response ok a (by omega)
  rwa [Int.sub_add_cancel] at d

theorem fixed (p : Bool) (l : m<256) (i : Int) (a : 205≤i) :
    (∃x : Row,x (i-1)=p ∧ Computes x i m Alarm) ↔ allowed p m=true := by
  constructor
  · rintro ⟨x,rfl,h⟩;exact necessary (westClock (by omega)) h
  intro g
  have z := allCases p m l g
  exact ⟨prepare (lookup p m) i,predecessor z i,builds z i a⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Triple
