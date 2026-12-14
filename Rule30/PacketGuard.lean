import Rule30.PacketRay

/-!
Two tests on the last digit of a prefix suffice for the entire
packet reader. They concern only the prefix, so every new register
and every new command suffix are allowed behind that same prefix.
-/
namespace Rule30.Diagonal.Packets
open Sections (drop Same)
open Forward (Op Ready state packet act)

structure Active (u : Tape) (n : Nat) : Prop where
  pos : 0 < n
  first : turn u (n-1) = zero
  second : (turn (turn u) (n-1)).1 = true

structure Frame (u : Tape) (n : Nat) (x : Bool) (w : Stream) : Prop where
  active : Active u n
  data : drop u n = marked x w

variable {u v : Tape} {n : Nat} {x : Bool} {w : Stream}

theorem Active.prefix (a : Active u n) (h : Same n u v) : Active v n := by
  have lt : n-1 < n := Nat.sub_lt a.pos (by decide)
  exact ⟨a.pos,(h.step _ lt).symm.trans a.first,by rw [← h.step.step _ lt,a.second]⟩

def guard (r : Row) (a : Int) :=
  r (a+1) = false ∧ r (a+2) = false ∧ r (a+3) = true

theorem active_iff {r : Row} (h : Blank r) (s : Nat) (p : 0 < n) :
    Active (pairAt r s) n ↔ guard (run r (s+n)) (↑s-↑n) := by
  have f : turn (pairAt r s) (n-1) =
      (run r (s+n) (↑s-↑n+1),run r (s+n) (↑s-↑n+2)) := by
    rw [← h.advance,Sweep.physical]
    congr 2 <;> omega
  have g : (turn (turn (pairAt r s)) (n-1)).1 =
      localRule (run r (s+n) (↑s-↑n+1)) (run r (s+n) (↑s-↑n+2))
        (run r (s+n) (↑s-↑n+3)) := by
    rw [← h.advance,← h.advance,Sweep.physical,show s+1+1+(n-1)=s+n+1 by omega]
    dsimp only [run,Rule30.step]
    congr 2 <;> omega
  constructor
  · rintro ⟨_,u,v⟩
    rw [f,zero,Prod.mk.injEq] at u
    rw [g,u.1,u.2] at v
    exact ⟨u.1,u.2,by simpa [localRule] using v⟩
  · rintro ⟨a,b,c⟩
    exact ⟨p,by rw [f,a,b];rfl,by rw [g,a,b,c];rfl⟩

theorem ready_iff (r : Row) (a : Int) :
    Ready r a x w ↔ guard r a ∧ readAt r a = marked x w := by
  constructor
  · intro h
    have g : Packet.Has r a 4 (state x) := h.reg
    have u := g 1 (by decide)
    have v := g 2 (by decide)
    have e := g 3 (by decide)
    refine ⟨⟨?_,?_,?_⟩,funext (diagonal h)⟩
    · cases x <;> exact u.symm
    · cases x <;> exact v.symm
    · cases x <;> exact e.symm
  rintro ⟨⟨g₁,g₂,g₃⟩,data⟩
  have p : Ready (Forward.reader.initial x w) 0 x w :=
    Forward.reader.initialized Forward.valid _ _
  have eq := read_equal (data.trans (funext (diagonal p)).symm)
  constructor
  · change Packet.Has r a 4 (state x)
    intro i hi
    have z : r a = x := by
      have e := congrFun data 0
      simpa [readAt,run,marked] using congrArg Prod.snd e
    match i with
    | 0 => rw [Int.natCast_zero,Int.add_zero,z];cases x <;> rfl
    | 1 => rw [show a+↑(1:Nat)=a+1 by omega,g₁];cases x <;> rfl
    | 2 => rw [show a+↑(2:Nat)=a+2 by omega,g₂];cases x <;> rfl
    | 3 => rw [show a+↑(3:Nat)=a+3 by omega,g₃];cases x <;> rfl
    | j+4 => omega
  · intro k
    change Packet.Has r (a-456*(↑k+1)) 456 (packet (w k))
    intro i hi
    rw [eq _ (by omega),show a-456*((k:Int)+1)+i-a+0=0-456*(↑k+1)+i by omega]
    exact chunk p k i hi

theorem frame_iff {r : Row} (h : Blank r) (s : Nat) (p : 0 < n) :
    Frame (pairAt r s) n x w ↔ Ready (run r (s+n)) (↑s-↑n) x w := by
  have e : drop (pairAt r s) n = readAt (run r (s+n)) (↑s-↑n) :=
    funext (tailAt r s n)
  rw [ready_iff,← active_iff h s p,← e]
  exact ⟨fun g => ⟨g.active,g.data⟩,fun ⟨a,b⟩ => ⟨a,b⟩⟩

theorem start (x : Bool) (w : Stream) : Frame (input x w) 2 x w := by
  rw [← initial,frame_iff (blank _ _) _ (by decide)]
  exact prepared x w

theorem Frame.physical (h : Frame u n x w) :
    Ready (run (realize u) n) (-(n:Int)) x w := by
  have f := (frame_iff (realized_blank u) 0 h.active.pos (x:=x) (w:=w))
  simpa only [realize_all,Nat.zero_add,Int.natCast_zero,Int.zero_sub] using
    f.mp (by rw [realize_all];exact h)

/-- The same test holds again after processing one command. It uses
the original diagonal transducer with no resets and no prefix erasure. -/
theorem Frame.next (h : Frame u n x w) :
    Frame (powers u 84) (n+228) (act (w 0) x) (fun i => w (i+1)) := by
  have e := Sweep.orbit (realized_blank u) 0 84
  rw [Nat.zero_add,realize_all] at e
  rw [← e,frame_iff (realized_blank _) _ (by omega),show 84+(n+228)=n+312 by omega,
      show ↑(84:Nat)-(↑(n+228:Nat):Int) = -↑n-144 by omega,run_add]
  exact Forward.next h.physical

end Rule30.Diagonal.Packets
