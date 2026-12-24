import Rule30.QueueDialCodaScan

/-! The open interval between successive records doubles in length
plus one. It is two copies of the previous interval, separated by a
single ordinary visit at the previous phase. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coda
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

abbrev Block (n : Nat) := Cell n → Cell n
abbrev Stage (c n : Nat) := Fin c × Cell n × Block n

variable {α : Type} {c n : Nat} (F : Feed α c) (D : Reader α n)

def interior (i : Nat) := segment F D (edge F i) (edge F i-1)

theorem tile (i s : Nat) (l : 0<s) (g : edge F i∣s) :
    segment F D s (edge F i-1)=interior F D i := by
  apply same
  intro d a b
  exact copy F i s _ d g (Nat.dvd_refl _) l (pos F i) a (by omega)

theorem blockStep (i : Nat) (x : Cell n) :
    interior F D (i+1) x=
      interior F D i (act D (F.mark (F.phase i) false) (interior F D i x)) := by
  have a := pos F i
  have b := pos F (i+1)
  have h := double F i
  have g := indexed F (show i≤i+1 by omega)
  have e : edge F (i+1)-1=edge F i+(edge F i-1) := by omega
  have mid : segment F D (edge F (i+1)) (edge F i) x=
      act D (F.mark (F.phase i) false) (interior F D i x) := by
    rw [show edge F i=edge F i-1+1 by omega,segment]
    dsimp only
    rw [
      show edge F (i+1)+(edge F i-1)+1=edge F (i+1)+edge F i by omega,
      middle,tile F D i _ b g]
  rw [interior,e,join,mid,tile F D i _ (by omega) (Nat.dvd_add g (Nat.dvd_refl _))]

def stage (start i : Nat) : Stage c n :=
  (F.phase i,now F D start (edge F i),interior F D i)

def evolve (q : Stage c n) : Stage c n :=
  let phase := q.1
  let x := q.2.1
  let B := q.2.2
  (F.spin phase,act D (F.mark (F.spin phase) true) (B x),
    fun y => B (act D (F.mark phase false) (B y)))

theorem stageStep (start i : Nat) (l : start≤edge F i) :
    stage F D start (i+1)=evolve F D (stage F D start i) := by
  have a := pos F i
  have h := double F i
  have y : now F D start (edge F (i+1))=
      act D (F.mark (F.spin (F.phase i)) true)
        (interior F D i (now F D start (edge F i))) := by
    have z : edge F (i+1)=edge F i+(edge F i-1)+1 := by omega
    rw [z,now,if_pos (by omega),←z,record,F.spins,more F D _ _ _ l]
    rfl
  have b : interior F D (i+1)=fun x => interior F D i
      (act D (F.mark (F.phase i) false) (interior F D i x)) :=
    funext (blockStep F D i)
  rw [stage,y,b,F.spins];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coda
