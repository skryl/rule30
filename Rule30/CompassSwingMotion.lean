import Rule30.CompassSwingContact

/-!
One signed position starts at zero. At each strobe it moves
at a fixed speed for the current leg. Three turns are given
by physical contacts. After the third turn it first stops at
zero. The controller does not compare two elapsed times.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Swing
def move (v : Int) : Nat → Int → Int
  | 0,x => x
  | n+1,x => move v n (x+v)

def Leg (a b : Nat) (v x y : Int) := ∃ n, a+n=b ∧ move v n x=y

inductive Home : Nat → Int → Nat → Prop
  | stop {s} : Home s 0 s
  | step {s z t} : z≠0 → Home (s+1) (z+8) t → Home s z t

def speed (b : Nat) := (8:Int)-↑(b%16)

def Journey (a h u v b t : Nat) :=
  ∃ x y z, Leg a h 8 0 x ∧ Leg h u (-8) x y ∧
    Leg u v (speed b) y z ∧ Home v z t

theorem bounded (b : Nat) : -8≤speed b ∧ speed b≤8 := by
  unfold speed
  omega

theorem stride (v : Int) (n : Nat) (x : Int) : move v n x=x+v*↑n := by
  induction n generalizing x with
  | zero => simp [move]
  | succ n ih =>
    rw [move,ih,Int.natCast_succ,Int.mul_add,Int.mul_one]
    omega

theorem leg (a b : Nat) (v x y : Int) :
    Leg a b v x y ↔ a≤b ∧ y=x+v*(↑b-↑a) := by
  constructor
  · rintro ⟨n,rfl,rfl⟩
    rw [stride,Int.natCast_add,show (↑a:Int)+↑n-↑a=↑n by omega]
    exact ⟨by omega,rfl⟩
  rintro ⟨e,rfl⟩
  exact ⟨b-a,by omega,by rw [stride,Int.ofNat_sub e]⟩

theorem home (s t : Nat) (z : Int) :
    Home s z t ↔ s≤t ∧ z+8*↑t=8*↑s := by
  constructor
  · intro h
    induction h with
    | stop => omega
    | step _ _ ih => omega
  rintro ⟨a,b⟩
  induction n : t-s generalizing z s with
  | zero =>
    rw [show z=0 by omega,show t=s by omega]
    exact .stop
  | succ n ih => exact .step (by omega) (ih _ _ (by omega) (by omega) (by omega))

theorem journey (a h u v b t : Nat) :
    Journey a h u v b t ↔
      a≤h ∧ h≤u ∧ u≤v ∧ v≤t ∧
        8*(t:Int)=8*↑a+16*((u:Int)-↑h)+↑(b%16)*((v:Int)-↑u) := by
  simp only [Journey,leg,home,speed,Int.sub_mul]
  constructor
  · rintro ⟨x,y,z,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,_,_⟩
    omega
  rintro ⟨_,_,_,_,_⟩
  exact ⟨_,_,_,⟨by omega,rfl⟩,⟨by omega,rfl⟩,⟨by omega,rfl⟩,by omega⟩

theorem scale (K b : Nat) :
    16*(K*8*(b/16))+b%16*(K*8)=8*(K*b) := by
  rw [Nat.mul_comm (b%16),Nat.mul_comm 16 (K*8*(b/16)),Nat.mul_assoc,
    ←Nat.mul_add,show b/16*16+b%16=b by omega,Nat.mul_comm K 8,Nat.mul_assoc]

theorem reflected (a h K b t : Nat) (lo : a≤h) (hi : h≤a+K*8)
    (large : 32≤b) :
    Journey a h (h+K*8*(b/16)) (h+K*8*(b/16+1)) b t ↔ t=a+K*b := by
  have e := scale K b
  have u := Nat.mul_le_mul_left K (show 8*(b/16+2)≤b by omega)
  rw [←Nat.mul_assoc,Nat.mul_add] at u
  rw [journey,Nat.mul_succ (K*8) (b/16),
    show (↑(h+(K*8*(b/16)+K*8)):Int)-↑(h+K*8*(b/16))=↑(K*8) by omega,
    show (↑(h+K*8*(b/16)):Int)-↑h=↑(K*8*(b/16)) by omega,←Int.natCast_mul]
  omega

end Rule30.Rotor.Front.Pair.Compass.Swing
