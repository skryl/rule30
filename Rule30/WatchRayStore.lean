import Rule30.WatchRayStoreCheck

/-!
Every first-symbol decision produced by the moving read head can
supply the external memory for another arbitrary list of commands.
The visible two-register prefix returns to its initial value.
-/
namespace Rule30.Watched.Control.Motion.Vault.Ray

open FeedRail

theorem archive_size : width archive=229 ∧ time archive=614 := by
  unfold archive
  have a : width (pulses 44 16400189486783)=0 ∧
      time (pulses 44 16400189486783)=44 := by decide +kernel
  rw [(plus _ _).1,(plus _ _).2,(plus _ _).1,(plus _ _).2,a.1,a.2,
      (turns_size 2).1,(turns_size 2).2,width,time,Op.width,Op.time,
      (turns_size 17).1,(turns_size 17).2]
  decide

theorem archive_ok {x : Nat} {b : Bool} (h : Duet.Holds x (position b)) :
    legal archive x=true ∧ ∃ s : Slot,
      s.pattern.has (result archive x) ∧ s.bit=(!b) := by
  cases b
  · obtain ⟨a,c⟩ := sound (x:=x) (p:=⟨42,[Duet.word 3]⟩) (List.mem_singleton.mpr h) raised
    rw [stored,Bool.or_eq_true] at c
    refine ⟨a,?_⟩
    rcases c with e|e
    · exact ⟨.one,beq_iff_eq.mp e,rfl⟩
    have f := beq_iff_eq.mp e
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide : Slot.delayed.pattern.size≤70))] at f
    exact ⟨.delayed,f,rfl⟩
  obtain ⟨a,c⟩ := sound (x:=x) (p:=⟨42,[Duet.word 1]⟩) (List.mem_singleton.mpr h) lowered
  exact ⟨a,.alternate,beq_iff_eq.mp c,rfl⟩

def remember (n : Nat) (b : Bool) := catchBit n b ++ archive

theorem remember_ok (n : Nat) (b : Bool) (x : Nat) :
    let u := walk x n
    legal (remember n b) u=true ∧ ∃ s : Slot,
      s.pattern.has (result (remember n b) u) ∧ s.bit=(!reply n b x) := by
  obtain ⟨a,c⟩ := capture n (walk x n) b
  obtain ⟨f,g⟩ := archive_ok c
  obtain ⟨_,_,_,r,t⟩ := join (catchBit n b) archive (fun _ => false) (walk x n)
  dsimp only
  rw [remember,r,t,a,f]
  exact ⟨rfl,g⟩

def send (n : Nat) (b : Bool) (p : Rail) (x : Nat) :=
  wire x n (compile (remember n b) p)

def landing (n : Nat) (b : Bool) (p : Rail) (x : Nat) :=
  frame (Diagonal.Packets.Ground.right (build p x) n)
    (time (remember n b)) (width (remember n b))

theorem written (n : Nat) (b : Bool) (x : Nat) (p : Rail) :
    let q := send n b p x
    let y := result (remember n b) (walk x n)
    landing n b q x=build p y ∧
    Stored (landing n b q x) (!reply n b x) ∧
    ∃ s : Slot,s.pattern.has y ∧ s.bit=(!reply n b x) := by
  obtain ⟨a,s,u,v⟩ := remember_ok n b x
  dsimp only
  rw [landing,send,across]
  have e := depart a p
  rw [source] at e
  rw [e,←v]
  exact ⟨rfl,s.stored u _,s,u,rfl⟩

end Rule30.Watched.Control.Motion.Vault.Ray
