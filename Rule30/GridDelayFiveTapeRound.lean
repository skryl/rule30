import Rule30.GridDelayFiveTape

/-!
One full return of the pulse-free controller, with an arbitrary
western tape. The controller repeats, the conditional selector flips,
and the next pair of instructions acts on the changed data.
-/
namespace Rule30.Grid.DelayWord.Five.Tape
open Ruler (frame)
open Receiver (evolved)

def cycle (a : Bits) : Bits :=
  ⟨!a.p,a.q,a.z ^^ !a.p,a.w ^^ a.z ^^ (a.q && !a.p)⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 36000000 in
theorem computed : ∀ p q z : Bool,
    evolved 8192 (2^4*Serial.word 0+pack ⟨p,q,z,false⟩)%16=
    pack ⟨!p,q,z ^^ !p,z ^^ (q && !p)⟩ := by
  decide +kernel

theorem target {x y : Row} (h : ∀ i> -33,x i=y i) (t : Nat) :
    read (frame x t)={(read (frame y t)) with
      w := x (-33) ^^ (read (frame y t)).w ^^ y (-33)} := by
  have u (i : Int) (l : -33<i) := Ruler.same (a:=-32)
    (fun k b => h k (by omega)) t i (by omega)
  unfold read
  rw [u (-30) (by decide),u (-31) (by decide),u (-32) (by decide),Ladder.toggle h]

theorem full {x : Row} (h : footer x) : read (frame x 8192)=cycle (read x) := by
  let y := replace x (-33) false
  have a : ∀ i> -33,x i=y i := by
    intro i l
    unfold y
    rw [replace,if_neg (by omega)]
  have g : footer y := fun i l => (a i (by omega)).symm.trans (h i l)
  have c : y (-33)=false := by simp [y,replace]
  let s := read x
  have p : read y=⟨s.p,s.q,s.z,false⟩ := by
    unfold s read
    rw [←a (-30) (by decide),←a (-31) (by decide),←a (-32) (by decide),c]
  have d : read (frame y 8192)=⟨!s.p,s.q,s.z ^^ !s.p,s.z ^^ (s.q && !s.p)⟩ := by
    apply act (installed g)
    rw [p]
    exact computed _ _ _
  rw [target a,d,c]
  change Bits.mk (!s.p) s.q (s.z ^^ !s.p) (s.w ^^ (s.z ^^ (s.q && !s.p)) ^^ false)=cycle s
  rw [Bool.xor_false,←Bool.xor_assoc,cycle]

def round (x : Row) (m : Nat) := frame x (8192*m)

theorem returns {x : Row} (h : footer x) (m : Nat) : footer (round x m) := by
  have a := Serial.forever (16*m)
  have b : Serial.word (16*m)=Serial.word 0 := by
    unfold Serial.word
    rw [show 16*m%16=0 by omega]
  have e : Serial.Present (Serial.tick (16*m)) 0 :=
    ⟨by rw [←b];exact a.1,a.2⟩
  intro i l
  have w := Ruler.same h (8192*m) i l
  rw [show 8192*m=512*(16*m) by omega] at w
  have f := Serial.extend e ((i+29).toNat+1) (i+29).toNat (by omega)
  have g := Serial.extend Serial.start ((i+29).toNat+1) (i+29).toNat (by omega)
  rw [show (-29:Int)+↑(i+29).toNat=i by omega] at f g
  unfold round
  rw [show 8192*m=512*(16*m) by omega]
  exact w.trans (f.trans g.symm)

theorem ten : tap 10= -30 := by
  apply (rays 10).unique
  rw [show 8*2^10=8192 by decide]
  constructor
  · have f := congrArg Bits.p (full (x:=seed) (fun _ _ => rfl))
    dsimp only [read,cycle] at f
    rw [f];decide
  intro i l
  have v := returns (x:=seed) (fun _ _ => rfl) 1 i (by omega)
  rwa [round,Nat.mul_one] at v

theorem detects {x : Row} (h : footer x) (t : Nat) :
    armed (frame x t) (-30) ↔ t%8192=0 := by
  have p : ∀ i> -30,frame x t i=frame seed t i :=
    fun i l => Ruler.same h _ _ (by omega)
  rw [higher (by decide) p,←ten,timing]
  change (∃ m,t=8192*m) ↔ _
  exact ⟨by rintro ⟨m,rfl⟩;omega,fun f => ⟨t/8192,by omega⟩⟩

theorem running {x : Row} (h : footer x) (m : Nat) :
    let y := round x m
    let a := read y
    let b := read (frame y 512)
    let c := read (frame y 1024)
    b=first a ∧ c=second b ∧ c=answer a ∧ read (round x (m+1))=cycle a := by
  have g := returns h m
  have p := execute g
  exact ⟨p.1,p.2.1,p.2.2,by
    rw [round,Nat.mul_succ,Ruler.add]
    exact full g⟩

end Rule30.Grid.DelayWord.Five.Tape
