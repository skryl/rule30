import Rule30.WatchHeadCanalForkBoard

/-! Check one proposed inverse strip by forward evolution. There
is no trust in the inverse computation. Rightmost discrepancies
would survive to its prescribed terminal interval. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork
open Packet
open Fast (Top)
open Lane.Slice
open Watched.Control.Motion.Vault (Ray.walk)

set_option exponentiation.threshold 40000
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000
set_option Elab.async false

elab "forkNat% " x:num : term => do return Lean.mkRawNatLit x.getNat

def initial : Nat := forkNat% 0x4449d07237472097bbd3de0c18ef76e51f1a4ecc338422c9d3b833ca405a50a067da2d028060bcd90a81b4aede7ba729c0771b18b377d75d56a9423eb045f36d02a99fde441b6f2c12387e2bcef5c6cdcbfd8991484b0cb8ce0e2f319c7b5fd6f2ef77621ffe2fbec06e97994a47ba87d1b46bed5c085d744afd6cfffa6bdfad1a078eb3cfdb8192b5ecaabbf244997e43eb929dcaa5b7a2131350e2399c1c3a57e482e6e65f170fe1c8614d46a4e72b41c12f448fd6170d647597ffd61f1eef759bef028593d2121d9d22190b2abaf6415f8dd109d4eccbbb4624f64311bfc5399c0985355212795ac0ef1162cd4eb96d71329f45923787ebcb49378e60543fbd99eee75bc45bbb959467e183b298a1f3cb22b52773e6f8559f114bf0b5448878e6f0f16a4501c63901de5feb103187fa30acf594fa02e4017ed0ddb72f21a3545a08b04048aa13dfbdd1544a6d7e35734daa117d8584f7d551946b7fb3fa2c5575942d2484f776cf871eb46b5852dbcaa12e828079a0235d9168c924b1fafa7d64e122e807519286baa09875e480ae086e812f7d8b08574aab08e61115e7dec09a1350e35ee0e9f29f4a741749ecd93bf7bff56bf594cd0dd7a97a7c0dbeb8c94e870b1aea52cf4e7a0aaef8f3fe11ff98c584d7748276792afc5b2d718dad566fcff04b4aeab4f3579b003686d85a3d633009a2c097eaba299d3144831ff07e8165a4d92db035fcf5c516947f960b08d4e7aaf733477f64797f147676d2be593aa847e40409b5c027863d003835adde76ac5d218232683b9ce434d75ceeb4093bddafaa834cd54ca7ad3dcc6014dd0c75d3f8e363a8acc66dd666be13ce9e0ca9fe9c0e3f1a8c639b8d6974b8e0a44a76759fed4282f13ad76942a35dad9c995b8ef634ca097053b1e4472956b92b830974265bb12a065c8ed990d4431307f01eba2a0141221b7d046a8f1ca92bf1d6e5d43d7905adf283dced27cfe4417f00d45bb9cfc222ee2ea67f2519ad512799d15073ff27e7933477024256e8aa4d7fdc2408a4a07e253e3f02b1e79f13b62e06524233abdccb1411f2a20e91f48f6b29a9a7b2559680e7a9cfb8c2add3d4a3619d994b83452bced5bc8bbfd4f068cbe5c45529adcacf0b526b321b601090296b2d2391ebcee90bbcee757f68a5d4e66f9e90521d26efb940c94d34acf7e8c15788810456522c0379934583993c230c208c35be542f3432f02d846d35df7c7efff1d39e3c6b3f3fa1a43ddc474a016e943e4bdb920819f9afbd43da8e6f5e9b774f60671fba63d8af92b1d40c1ea6eb688809092e9780d8f430a5074a20bf30ca574591fc36bc4c2ccbd387d9b1186e4a1f1ae1fac8dffc4e4d8f91b07aa0a6d5c77bb05224f8ae19b159b4201d379d9515ea1a68a4c43f162e081cda3e87526ef7cf086f16d2e47c59c4bd6e247ecfcc0bc6be0cc90c0c2b82988f30fbc9257eaf0fb650b8d83afbd41b762eb28b465657ec6886816f1561f11d8ad01583657a1faebb643b9c618755c8efb5ba73afb93819a47aefa34e081c8c89598368997f35fd6a8511282beeec455e8955503db2acec8196842b8ea8e5758e85a469d938df70921cfef3beac840b252e9d1d5a2dbc2793638bc89a9b3d7e894af53c7475fdbeea96e6e188785f76b47029673ab2101e4b450a70909874e6469f11f8761bcfd57f8b2fc6b374d68a8e5cda57212987670aa9b650f7c96ae0f40d318fa4fa2eb7caa95e0902d33c689c7d97634c276eeca23a7699fee1216fc1809401f04c672aab1dba3734b2c978fb1da8524843cd4ab7611db98128e9e8d97c902c746784c7fc40648f59616b5b39e8239bbf8bafa2e34cb54fc5e047f9960cd09ad9243542e4b0c32286adb035a12492eff6624299b949aa41eb8edd1bae8b59df4f58a93e6e38b122f26d084127ffa56036263de96db0dcf0dcb8fb4b5d19c7f44b557b0977eecd900983c8c1f70019db2ed6fac536f3d970289f3d399f7f9579e8eef335d171194b6506bd58a41970c43fd5f6e4ef5d76607acac76d9e1438b1d2a1d6cc16e11d5a68fc6e7369de59d7123d4d566b1906cc4309eba4e4a75bfbf583a5fd48fc5833c667b79b615126ff4accd87a6444f0832977a89c271d9926f08e4544e57dd4f1a7d505aa928923690dd5492704a67992e761ca6dc0db4872f08ef9b0f67098edcbf5b5c61eddd5ade27ddd9f5ac75626397b1013b947ab828b1bbc9b605e61bb36774b6163583543dd274e9f8fe6d6de785d285955fd9f55766cec3ff82e70e12007d3abcc1adc13f0d1b0bee9e0c0e0a5d0cf641a3ca7f131cb9332814ac3bf15943511d6f3bbed8a468b8dd5891d748cf3a7018664a8a867cc6fc54bd3b72225ca3603127b17899a9b13e68ac8580c16bc802d83d43a35a75b91357511d440af3dd3ad37233a85f30aa71690802ec3dfac25a3a5179910a75747aab621a838986e7d716d7ad6e9996998fda7df595c2239aedcbb2f96295ccf33b9de7ba6271dac402702182c8c0ebaad2b21173dbf7b66932c1f6c00d58117265be5c44b2fd7263ae1248703b9341060aca

laneCone target initial 7090 14600 1024

theorem topWord : initial >>> 14600=seed := by decide +kernel
theorem terminal :
    (target >>> 533)%2^(14585-533)=target%2^(14585-533) ∧
    (∀ i : Fin 533, target.testBit i.val=ground 0 ((14584-i.val)%533)) ∧
    (∀ i : Fin 15, target.testBit (14585+i.val)=cap.testBit i.val) := by decide +kernel
private theorem reduce {a w p : Nat} (l : 0<p)
    (e : (a >>> p)%2^(w-p)=a%2^(w-p)) (i : Nat) (h : i<w) :
    a.testBit i=a.testBit (i%p) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases k : i<p
    · rw [Nat.mod_eq_of_lt k]
    have q := congrArg (fun x => Nat.testBit x (i-p)) e
    dsimp only at q
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
      decide_eq_true (by omega : i-p<w-p),Bool.true_and,Bool.true_and,
      Nat.testBit_shiftRight,show p+(i-p)=i by omega] at q
    exact q.trans ((ih _ (by omega : i-p<i) (by omega)).trans
      (congrArg _ (Nat.mod_eq_sub_mod (by omega : p≤i)).symm))


theorem outputAt (i : Nat) (l : i<14585) :
    target.testBit i=ground 0 (14584-i) := by
  rw [reduce (by decide) terminal.1 _ l,terminal.2.1 ⟨i%533,by omega⟩]
  dsimp only
  rw [show (14584-i%533)%533=(14584-i)%533 by omega,Canal.period]

def start (n : Nat) := root n-14600
def endAt (n : Nat) := station n-14584
def whole (a b : Bool) := change initial a b 14600

variable (n : Nat)

theorem date : start n+↑(7090:Nat)=endAt n := by unfold start endAt root;omega

theorem aligned :
    Has (run (setup n) 7090) (endAt n) 14600 target := by
  intro i l
  by_cases w : i<14585
  · rw [outputAt _ w,show endAt n+↑i=station n-↑(14584-i:Nat) by unfold endAt;omega]
    exact (active n _).symm
  have p := terminal.2.2 ⟨i-14585,by omega⟩
  dsimp only at p
  rw [show 14585+(i-14585)=i by omega] at p
  rw [p,show endAt n+↑i=station n+1+↑(i-14585:Nat) by unfold endAt;omega,
    landing _ _ (by omega),upper]

theorem recovered : Top (setup n) (start n) initial := by
  have high (i : Nat) : initial.testBit (14600+i)=setup n (start n+↑(14600:Nat)+↑i) := by
    rw [←Nat.testBit_shiftRight,topWord,
      show start n+↑(14600:Nat)=root n by unfold start;omega,surface]
  have h : Has (setup n) (start n) (14600+2*7090) initial := by
    apply recover target_certified (fun i _ => high i)
    rw [date]
    exact aligned n
  intro i
  by_cases e : i<14600
  · exact (h i (by omega)).symm
  have q := high (i-14600)
  rw [show 14600+(i-14600)=i by omega,show start n+↑(14600:Nat)+↑(i-14600:Nat)=start n+↑i by omega] at q
  exact q.symm

theorem allBits (a b : Bool) : Top (board n a b) (start n) (whole a b) :=
  replacement n a b (recovered n) (by unfold start;omega) (prepared n).1 (prepared n).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork
