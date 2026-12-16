import Rule30.CompassQueueFlareDriftMeet

/-! The receiver is unchanged until the approaching wave. A moving single bit is low through every prior checkpoint, on the same orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Meet
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t : Nat}

theorem field (h : ∀j : Int, j<13 → x j=bit (38+j)) : Contact x true := by
  constructor
  · intro j b
    rw [h _ (by omega)]
    congr 1;omega
  apply Cut.packedWord (z:=8)
  intro j l
  rw [h _ (by omega),show (38:Int)+(9+↑j)=47+↑j by omega]
  exact (by decide +kernel : ∀b : Fin 4, (8:Nat).testBit b.val=bit (47+↑b.val))
    ⟨j,l⟩

theorem blank (q i : Nat) : Contact (localRow bare q i) true := by
  apply field
  intro j _
  rw [localRow,slide,Mill.Socket.orbit]
  exact same (by unfold offset;omega)

theorem Sent.unchanged (s : Sent x p) {j : Int} (h : j<pos p-17-↑(t/2)) :
    run x t j=run bare t j := by
  rw [Mill.Socket.orbit]
  by_cases b : t<33
  · obtain ⟨y,f,rfl⟩ := s
    rw [Cut.baseRun (f.west false false true) t j (by rw [←basePos] at h;omega)]
    exact same (by unfold Mill.base;omega)
  obtain ⟨y,f,rfl⟩ := s
  have z := f.flight (z:=false) (a:=false) (b:=true) (c:=false) (by decide) (t-33)
  rw [Mill.Socket.change,if_neg (by decide),←run_add,show 15+(18+(t-33))=t by omega] at z
  rw [z.1 j (by unfold center site station pos at *;omega)]
  exact same (by unfold phase center site;omega)

theorem Sent.before (s : Sent x p) (l : q+i<p) : Contact (localRow x q i) true := by
  apply field
  intro j c
  rw [localRow,slide,s.unchanged (by unfold pos offset;omega),Mill.Socket.orbit]
  exact same (by unfold offset;omega)

theorem Sent.low (s : Sent x p) (l : q+i<p) :
    pointValue x q i=false := pin (s.before l)

theorem Sent.firstMoving (s : Sent x p) (l : 0<p) :
    (∀i<p,pointValue x 0 i=false) ∧ pointValue x 0 p=true :=
  ⟨fun _ g => s.low (by omega),s.high l (by omega)⟩

theorem position (i : Nat) :
    point 0 i=rail (2*i)-4 ∧ trial i=lap (2*i)+11 ∧
    point 0 i=597+↑(trial i)-15 := by unfold point offset trial rail lap;omega

theorem Sent.heads (s : Sent x p) (l : n<2*p) :
    view (run x (lap n)) (rail n)=Duet.start false true ∧
    view (run x (lap n+1)) (rail n+1)=Duet.singleton true := by
  have eq (t : Nat) (b : t=lap n ∨ t=lap n+1) :
      view (run x t) (597+↑t)=view (run bare t) (597+↑t) := by
    unfold view key
    repeat' rw [s.unchanged (by unfold pos;unfold lap at b;omega)]
  have a := eq (lap n) (Or.inl rfl)
  have b := eq (lap n+1) (Or.inr rfl)
  rw [periodic] at a
  rw [run_add bare (lap n) 1,periodic,
    show (597:Int)+↑(lap n+1)=rail n+1 by unfold rail;omega] at b
  exact ⟨a.trans (payload n true).2.2.1,b.trans (payload n true).2.2.2.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Meet
