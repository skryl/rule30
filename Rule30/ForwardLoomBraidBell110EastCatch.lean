import Rule30.ForwardLoomBraidBell110EastEscort

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

open Plan.Packed (bit)

variable {x : Row} {k : Nat}

def strike (x : Row) (q : Key) :=
  Has (run x (10055-age q)) (6+offset q) (width q) (symbol q)

theorem Live.catch (h : Live x true) (q : Key) (s : strike x q) : read (face x)=true := by
  obtain ⟨j,v,l,a,w⟩ := packLeg h.leg
  have signal : ∀i,i<width q →
      bit 256 (line v (date q)) (place q+i) j=(symbol q).testBit i := by
    intro i b
    have n := fits q
    have r := w.after (date q) (m:=26-2*date q) (by omega) (place q+i) (by omega)
    have z := s i b
    have t : age q≤10 := (by decide : ∀q : Key,age q≤10) q
    rw [←run_add,show 10045+date q=10055-age q by unfold date;omega,
      show (-4:Int)+↑(date q)+↑(place q+i:Nat)=6+↑(offset q)+↑i by unfold date place;omega] at r
    rw [parallel l v _ _ (by omega),r]
    exact z.symm
  have used := accepts l a q signal
  have p (i : Nat) (b : i<6) :
      bit 256 (line v 10) i j=face x i := by
    have r := w.after 10 (m:=6) (by decide) i b
    rw [←run_add,show (-4:Int)+↑(10:Nat)+↑i=6+↑i by omega] at r
    exact (parallel l v 10 i b).trans r
  rw [p 2 (by decide),p 3 (by decide),p 4 (by decide)] at used
  exact used

theorem Live.direct (h : Live x true) (s : Has (run x 10055) 9 4 6) :
    read (face x)=true := by
  have a : face x 3=false := (s 0 (by decide)).symm
  have b : face x 4=true := (s 1 (by decide)).symm
  rw [read,mux,a,b]
  rfl

/-- A sufficient packet can arrive strictly before the nominal sample. -/
def PacketAt (x : Row) (k : Nat) :=
  (∃q : Key,strike (run x (period*k)) q) ∨ Has (run x (period*k+10055)) 9 4 6

theorem Live.receive (h : Live x true) (s : PacketAt x k) :
    ∃i,i≤k ∧ Fires x i ∧ First (alarm x) (due i) ∧ First (mark x) (due i) := by
  rcases choice x k with a|⟨i,l,b⟩
  · have w := h.waiting a
    have p : probe x k=true := by
      rcases s with ⟨q,g⟩|g
      · exact w.catch q g
      rw [run_add] at g
      exact w.direct g
    have b : Fires x k := ⟨a,p⟩
    exact ⟨k,by omega,b,(h.first b).2,(h.first b).1⟩
  exact ⟨i,by omega,b,(h.first b).2,(h.first b).1⟩

theorem packet0110 (s : Has (run x (period*k+10055)) 9 4 6 ∨
    Has (run x (period*k+10054)) 9 4 6) : PacketAt x k := by
  rcases s with q|q
  · exact .inr q
  rw [run_add] at q
  exact .inl ⟨9,q⟩

theorem packet101 (s : ∃d : Nat,d≤2 ∧ Has (run x (period*k+(10055-d))) 8 3 5) :
    PacketAt x k := by
  obtain ⟨d,l,s⟩ := s
  rw [run_add] at s
  rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with rfl|rfl|rfl
  · exact .inl ⟨0,s⟩
  · exact .inl ⟨1,s⟩
  exact .inl ⟨2,s⟩

theorem packet11001 (s : ∃d : Nat,2≤d ∧ d≤7 ∧ Has (run x (period*k+(10055-d))) 8 5 19) :
    PacketAt x k := by
  obtain ⟨d,l,u,s⟩ := s
  rw [run_add] at s
  rcases (show d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl ⟨3,s⟩
  · exact .inl ⟨4,s⟩
  · exact .inl ⟨5,s⟩
  · exact .inl ⟨6,s⟩
  · exact .inl ⟨7,s⟩
  exact .inl ⟨8,s⟩

end Rule30.ForwardLoom.Braid.Bell110Dock.East
